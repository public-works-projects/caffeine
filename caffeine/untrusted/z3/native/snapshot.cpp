#include "snapshot.h"

#include "api/api_context.h"
#include "ast/ast.h"
#include "ast/datatype_decl_plugin.h"
#include <stdexcept>
#include <utility>

namespace caffeine {
snapshot_writer::snapshot_writer(Z3_context context, std::size_t limit) :
    m_context(context), m_limit(limit) {
    text("[");
}

void snapshot_writer::text(std::string_view fragment) {
    if (fragment.size() > m_limit - m_text.size())
        throw std::length_error("solver snapshot exceeds observation budget");
    m_text.append(fragment);
}

void snapshot_writer::string(std::string_view value) {
    constexpr char digits[] = "0123456789abcdef";
    text("\"");
    for (unsigned char c : value) {
        if (c == '\\')
            text("\\\\");
        else if (c == '"')
            text("\\\"");
        else if (c < 32) {
            char encoded[] = {'\\', 'u', '0', '0', digits[c >> 4], digits[c & 15]};
            text(std::string_view(encoded, sizeof(encoded)));
        }
        else {
            const char ch = static_cast<char>(c);
            text(std::string_view(&ch, 1));
        }
    }
    text("\"");
}

void snapshot_writer::name(symbol const& value) {
    if (value.is_null())
        text("null");
    else if (value.is_numerical()) {
        text("{\"int\":");
        number(value.get_num());
        text("}");
    }
    else
        string(value.bare_str());
}

void snapshot_writer::number(unsigned value) {
    text(std::to_string(value));
}

void snapshot_writer::separator(unsigned index) {
    if (index)
        text(",");
}

void snapshot_writer::expression(expr const& term, unsigned depth) {
    if (depth >= 128)
        throw std::length_error("solver snapshot exceeds nesting limit");
    if (is_app(&term))
        application(*to_app(&term), depth);
    else if (is_var(&term)) {
        text("[\"var\",");
        number(to_var(&term)->get_idx());
        text(",");
        sort_name(term.get_sort());
        text("]");
    }
    else if (is_forall(&term) || is_exists(&term))
        quantified(*to_quantifier(&term), depth);
    else
        throw std::runtime_error("unsupported solver snapshot expression");
}

void snapshot_writer::application(app const& term, unsigned depth) {
    const auto kind = Z3_get_decl_kind(m_context, of_func_decl(term.get_decl()));
    if (kind == Z3_OP_UNINTERPRETED && term.get_decl()->is_polymorphic()) {
        auto* root = mk_c(m_context)->m().poly_root(term.get_decl());
        if (m_seen_schemes.insert(root).second)
            m_schemes.push_back(root);
        m_polymorphic = true;
    }
    text("[\"app\",");
    if (kind == Z3_OP_BNUM) {
        word_numeral(term);
    }
    else if (kind == Z3_OP_EXTRACT) {
        word_extract(term);
    }
    else if (kind == Z3_OP_ANUM) {
        const auto* value = Z3_get_numeral_string(m_context, of_ast(const_cast<app*>(&term)));
        if (!value || !*value)
            throw std::runtime_error("invalid solver numeral");
        string(value);
    }
    else if (kind == Z3_OP_DT_IS || kind == Z3_OP_DT_RECOGNISER) {
        auto* constructor = mk_c(m_context)->dtutil().get_recognizer_constructor(term.get_decl());
        name(constructor->get_name());
    }
    else
        name(term.get_decl()->get_name());
    text(",");
    number(kind);
    text(",");
    sort_name(term.get_sort());
    text(",[");
    for (unsigned i = 0; i < term.get_num_args(); ++i) {
        separator(i);
        expression(*term.get_arg(i), depth + 1);
    }
    text("]]");
}

void snapshot_writer::word_numeral(app const& term) {
    // Read the existing numeral without creating an AST or pinning the term.
    // Validate width before asking for its unsigned value.
    const auto width = word_width(term.get_sort());
    rational value;
    unsigned numeral_width = 0;
    if (!width || term.get_num_args() ||
        !mk_c(m_context)->bvutil().is_numeral(&term, value, numeral_width) ||
        numeral_width != width || !value.is_int() || value.is_neg() ||
        value.prev_power_of_two() >= width)
        throw std::runtime_error("invalid solver word numeral");
    string(value.to_string());
}

void snapshot_writer::word_extract(app const& term) {
    const auto* rank = term.get_decl();
    if (term.get_num_args() != 1 || rank->get_num_parameters() != 2 ||
        !rank->get_parameter(0).is_int() || !rank->get_parameter(1).is_int())
        throw std::runtime_error("invalid solver extract rank");
    const int hi = rank->get_parameter(0).get_int();
    const int lo = rank->get_parameter(1).get_int();
    const auto output = word_width(term.get_sort());
    const auto input = word_width(term.get_arg(0)->get_sort());
    if (lo < 0 || hi < lo || static_cast<unsigned>(hi) >= input ||
        static_cast<unsigned>(hi - lo) + 1 != output)
        throw std::runtime_error("invalid solver extract indices");
    text("{\"indexed\":\"extract\",\"indices\":[");
    number(hi);
    text(",");
    number(lo);
    text("]}");
}

void snapshot_writer::quantified(quantifier const& term, unsigned depth) {
    text(is_forall(&term) ? "[\"forall\",[" : "[\"exists\",[");
    for (unsigned i = 0; i < term.get_num_decls(); ++i) {
        separator(i);
        text("[");
        name(term.get_decl_name(i));
        text(",");
        sort_name(term.get_decl_sort(i));
        text("]");
    }
    text("],");
    expression(*term.get_expr(), depth + 1);
    text(",{\"qid\":");
    name(term.get_qid());
    text(",\"skid\":");
    name(term.get_skid());
    text(",\"weight\":");
    number(term.get_weight());
    patterns(term, depth);
    text("}]");
}

void snapshot_writer::patterns(quantifier const& term, unsigned depth) {
    text(",\"patterns\":[");
    for (unsigned i = 0; i < term.get_num_patterns(); ++i) {
        separator(i);
        text("[");
        auto const* group = to_app(term.get_pattern(i));
        for (unsigned j = 0; j < group->get_num_args(); ++j) {
            separator(j);
            expression(*group->get_arg(j), depth + 1);
        }
        text("]");
    }
    text("],\"no_patterns\":[");
    for (unsigned i = 0; i < term.get_num_no_patterns(); ++i) {
        separator(i);
        expression(*term.get_no_pattern(i), depth + 1);
    }
    text("]");
}

void snapshot_writer::schemes() {
    if (m_schemes.empty())
        return;
    text(",\"schemes\":[");
    unsigned index = 0;
    for (auto* decl : m_schemes) {
        separator(index++);
        text("[");
        name(decl->get_name());
        text(",[");
        for (unsigned i = 0; i < decl->get_arity(); ++i) {
            separator(i);
            sort_name(decl->get_domain(i));
        }
        text("],");
        sort_name(decl->get_range());
        text("]");
    }
    text("]");
}

void snapshot_writer::append_pair(sort* from, sort* to) {
    separator(!m_empty);
    m_empty = false;
    text("[");
    sort_name(from);
    text(",");
    sort_name(to);
    text("]");
}

snapshot_writer::range snapshot_writer::append(expr const& term) {
    separator(!m_empty);
    m_empty = false;
    const auto start = m_text.size();
    expression(term, 0);
    return {start, m_text.size() - start};
}

std::string snapshot_writer::finish_pairs() {
    text("]");
    return std::move(m_text);
}

std::string snapshot_writer::finish() {
    datatype_metadata();
    text("]");
    return std::move(m_text);
}
}
