#include "snapshot.h"

#include "api/api_context.h"
#include "ast/datatype_decl_plugin.h"

#include <stdexcept>

namespace caffeine {
namespace {
// The SMT parser retains positions but discards the names in `par`.
std::string formal_name(std::size_t index) {
    return "T" + std::to_string(index);
}
}

bool snapshot_writer::sort_variable(sort* type) {
    for (std::size_t i = 0; i < m_formal_sorts.size(); ++i) {
        if (type == m_formal_sorts[i]) {
            m_polymorphic = true;
            text("{\"var\":");
            string(formal_name(i));
            text("}");
            return true;
        }
    }
    if (!type->is_type_var())
        return false;
    // A free schematic sort in a datatype template could alias a formal.
    if (!m_formal_sorts.empty())
        throw unsupported_snapshot_sort{};
    m_polymorphic = true;
    text("{\"var\":");
    name(type->get_name());
    text("}");
    return true;
}

unsigned snapshot_writer::word_width(sort* type) {
    const auto native = of_sort(type);
    if (Z3_get_sort_kind(m_context, native) != Z3_BV_SORT)
        return 0;
    const auto width = Z3_get_bv_sort_size(m_context, native);
    // A supported source word can widen during preprocessing. For example,
    // the carry computation on a 64-bit word extracts bit 64 of a 65-bit sum.
    if (!width || width > 128)
        throw unsupported_snapshot_sort{};
    return width;
}

void snapshot_writer::sort_name(sort* type, unsigned depth) {
    if (!type)
        throw std::runtime_error("unresolved datatype field sort");
    if (depth >= 128)
        throw std::length_error("solver snapshot sort exceeds nesting limit");
    if (sort_variable(type))
        return;
    if (const auto width = word_width(type)) {
        text("{\"word\":");
        number(width);
        text("}");
        return;
    }

    const auto& sort = type->get_name();
    const unsigned count = type->get_num_parameters();
    const bool datatype = mk_c(m_context)->dtutil().is_datatype(type);
    const unsigned start = datatype ? 1 : 0;
    if (datatype) {
        // Native datatype slot zero holds the symbol, followed by sort arguments.
        if (count == 0 || !type->get_parameter(0).is_symbol() ||
            type->get_parameter(0).get_symbol() != sort)
            throw unsupported_snapshot_sort{};
        if (m_seen_datatypes.insert((sort.is_numerical() ? "#" : "$") + sort.str()).second)
            m_datatypes.push_back(type);
        text("{\"datatype\":");
    }
    else if (count != 0) {
        text("{\"sort\":");
    }
    name(sort);
    if (count != start) {
        m_polymorphic = true;
        text(",\"args\":[");
        for (unsigned i = start; i < count; ++i) {
            const auto& argument = type->get_parameter(i);
            if (!argument.is_ast() || !is_sort(argument.get_ast()))
                throw unsupported_snapshot_sort{};
            separator(i != start);
            sort_name(to_sort(argument.get_ast()), depth + 1);
        }
        text("]");
    }
    if (datatype || count != 0)
        text("}");
}

void snapshot_writer::datatype_metadata() {
    if (m_datatypes.empty() && m_schemes.empty())
        return;
    separator(!m_empty);
    text("{\"datatypes\":[");
    // Datatype fields add dependencies. A type is queued only once, even
    // when recursive or part of a mutually recursive declaration.
    for (std::size_t i = 0; i < m_datatypes.size(); ++i) {
        separator(i != 0);
        datatype(m_datatypes[i]);
    }
    text("]");
    const auto datatype_count = m_datatypes.size();
    schemes();
    if (m_datatypes.size() != datatype_count)
        throw std::logic_error("datatype referenced after snapshot metadata was written");
    text("}");
}

void snapshot_writer::datatype(sort* type) {
    // Read the definition descriptors instead of the constructor/accessor
    // caches, which can instantiate new function declarations on demand.
    auto const& plugin = mk_c(m_context)->dtutil().plugin();
    if (!plugin.is_declared(type))
        throw std::runtime_error("observed datatype has no definition");
    auto const& def = plugin.get_def(type);
    auto const& formals = def.params();
    if (type->get_num_parameters() != formals.size() + 1)
        throw unsupported_snapshot_sort{};
    m_formal_sorts = {formals.data(), formals.size()};
    text("[");
    name(type->get_name());
    text(",[");
    unsigned ctor_index = 0;
    for (auto const* constructor : def) {
        separator(ctor_index++);
        text("[");
        name(constructor->name());
        text(",[");
        unsigned field_index = 0;
        for (auto const* field : *constructor) {
            separator(field_index++);
            text("[");
            name(field->name());
            text(",");
            sort_name(field->range());
            text("]");
        }
        text("]]");
    }
    text("]");
    if (!m_formal_sorts.empty()) {
        text(",[");
        for (std::size_t i = 0; i < m_formal_sorts.size(); ++i) {
            separator(i != 0);
            string(formal_name(i));
        }
        text("]");
    }
    text("]");
    m_formal_sorts = {};
}
}
