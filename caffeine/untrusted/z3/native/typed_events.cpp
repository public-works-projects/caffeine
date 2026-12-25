#include "typed_events.h"

#include "ast/polymorphism_util.h"
#include "math/lp/caffeine_hnf.h"
#include "smt/caffeine_arithmetic.h"
#include "smt/fingerprints.h"
#include <new>
#include <stdexcept>

namespace caffeine {
namespace {
std::string_view assertion_prefix(arithmetic_row const& row) {
    // These are the application headers used by snapshot_writer. Polarity
    // and equality are handled here without allocating a solver term.
    static const auto not_header = "[\"app\",\"not\"," + std::to_string(Z3_OP_NOT) + ",\"Bool\",[";
    static const auto eq_header = "[\"app\",\"=\"," + std::to_string(Z3_OP_EQ) + ",\"Bool\",[";
    if (row.rhs)
        return eq_header;
    return row.negated ? std::string_view(not_header) : std::string_view{};
}

std::string exact_assertion(std::string_view parsed, std::span<snapshot_writer::range const> ranges,
                            std::string_view prefix, std::string_view lhs, std::string_view rhs) {
    for (std::size_t i = 0; i < ranges.size(); ++i) {
        const auto [start, size] = ranges[i];
        const auto expected_size = prefix.size() + lhs.size() + (rhs.empty() ? 0 : 1 + rhs.size()) +
                                   (prefix.empty() ? 0 : 2);
        if (size != expected_size)
            continue;
        auto input = parsed.substr(start, size);
        if (!input.starts_with(prefix) || !input.substr(prefix.size()).starts_with(lhs))
            continue;
        input.remove_prefix(prefix.size() + lhs.size());
        if (!rhs.empty()) {
            if (!input.starts_with(',') || !input.substr(1).starts_with(rhs))
                continue;
            input.remove_prefix(1 + rhs.size());
        }
        if (input == (prefix.empty() ? "" : "]]"))
            return ",\"assertion\":" + std::to_string(i);
    }
    return {};
}

std::string unique_assertion(std::string_view parsed, std::span<snapshot_writer::range const> ranges,
                             std::string_view root) {
    auto match = ranges.size();
    std::size_t end = 0;
    for (std::size_t i = 0; i < ranges.size(); ++i) {
        const auto [start, size] = ranges[i];
        if (start < end || start > parsed.size() || size == 0 || size > parsed.size() - start)
            return {};
        end = start + size;
        if (size == root.size() && parsed.substr(start, size) == root) {
            if (match != ranges.size())
                return {};
            match = i;
        }
    }
    return match == ranges.size() ? std::string{} : ",\"assertion\":" + std::to_string(match);
}

void append_row(std::string& output, arithmetic_row const& row, unsigned& term_index,
                std::string const& origin, bool weighted) {
    if (term_index)
        output += ',';
    output += '{';
    if (weighted)
        output += "\"coefficient\":\"" + row.coefficient.to_string() + "\",";
    if (row.rhs) {
        output += "\"lhs\":" + std::to_string(term_index++);
        output += ",\"rhs\":" + std::to_string(term_index++);
    }
    else {
        output += "\"atom\":" + std::to_string(term_index++);
        output += row.negated ? ",\"negated\":true" : ",\"negated\":false";
    }
    output += origin + '}';
}

unsigned append_rows(std::string& output, snapshot_writer& terms, std::span<arithmetic_row const> rows,
                     std::string_view parsed, std::span<snapshot_writer::range const> assertion_ranges,
                     std::size_t limit, bool weighted) {
    unsigned index = 0;
    for (auto const& row : rows) {
        if (weighted && row.coefficient.bitsize() > 4096)
            throw std::length_error("arithmetic coefficient exceeds observation limit");
        auto lhs = terms.append(*row.lhs);
        auto rhs = row.rhs ? terms.append(*row.rhs) : snapshot_writer::range{0, 0};
        auto origin = exact_assertion(parsed, assertion_ranges, assertion_prefix(row), terms.view(lhs), terms.view(rhs));
        append_row(output, row, index, origin, weighted);
        if (output.size() > limit)
            throw std::length_error("arithmetic observations exceed observation limit");
    }
    return index;
}

constexpr std::string_view end_rows = "],\"terms\":";

void finish_arithmetic(std::string& output, snapshot_writer& terms, std::size_t limit,
                       std::string_view separator, std::string_view suffix = "") {
    auto captured = terms.finish();
    if (output.size() + separator.size() + captured.size() + suffix.size() + 1 > limit)
        throw std::length_error("arithmetic observations exceed observation limit");
    output += separator;
    output += captured;
    output += suffix;
    output += '}';
}

char const* inference_name(inference_kind kind) {
    switch (kind) {
    case inference_kind::derived_bound: return "derived_bound";
    case inference_kind::integer_cut: return "integer_cut";
    }
    throw std::logic_error("invalid arithmetic inference kind");
}

void append_hnf(std::string& output, hnf_cut const& cut, std::size_t limit) {
    // Each coefficient applies to the row in upper-bound form. A lower
    // bound lhs >= rhs becomes -lhs <= -rhs before taking the weighted sum.
    std::string extension = ",\"hnf\":{\"premises\":[";
    bool first = true;
    for (auto const& premise : cut.premises) {
        if (!first)
            extension += ',';
        first = false;
        extension += "{\"row\":" + std::to_string(premise.support) +
                     ",\"coefficient\":\"" + premise.coefficient +
                     (premise.upper ? "\",\"direction\":\"upper\"}" : "\",\"direction\":\"lower\"}");
    }
    extension += "],\"pre_floor\":\"" + cut.pre_floor + "\",\"floor\":\"" + cut.floor + "\"}";
    if (extension.size() <= limit - output.size()) {
        output.reserve(output.size() + extension.size());
        output.pop_back();
        output += extension;
        output += '}';
    }
}
}

std::string typed_events::one(expr const& term) const {
    snapshot_writer writer(m_context, m_limit);
    writer.append(term);
    return writer.finish();
}

std::string typed_events::specialize(expr const& original, expr const& instance,
                                    polymorphism::substitution const& substitution) const {
    // The map can be triangular. Report each actual pair, without applying
    // the substitution again (which could allocate terms in the solver).
    snapshot_writer pairs(m_context, m_limit);
    for (auto const& [key, value] : substitution)
        pairs.append_pair(key, value);
    return "specialize {\"substitution\":" + pairs.finish_pairs() +
           ",\"original\":" + one(original) + ",\"instance\":" + one(instance) + "}";
}

std::string typed_events::replace(char const* action, quantifier const& quant, unsigned binder,
                                 expr const& term) const {
    return std::string(action) + " {\"quantifier\":" + one(quant) +
           ",\"binder\":" + std::to_string(binder) + ",\"term\":" + one(term) + "}";
}

std::string typed_events::instance(char const* action, quantifier const& quant,
                                  smt::fingerprint const& fingerprint) const {
    snapshot_writer args(m_context, m_limit);
    for (unsigned i = 0; i < fingerprint.get_num_args(); ++i)
        args.append(*fingerprint.get_arg(i)->get_expr());
    return std::string(action) + " {\"quantifier\":" + one(quant) +
           ",\"arguments\":" + args.finish() + "}";
}

std::string typed_events::linear_conflict(std::span<arithmetic_row const> rows, std::string_view parsed,
                                        std::span<snapshot_writer::range const> assertion_ranges) const {
    snapshot_writer terms(m_context, m_limit);
    std::string output = "arithmetic {\"kind\":\"linear_conflict\",\"rows\":[";
    append_rows(output, terms, rows, parsed, assertion_ranges, m_limit, true);
    finish_arithmetic(output, terms, m_limit, end_rows);
    return output;
}

std::string typed_events::inference(inference_kind kind, expr const& conclusion, bool negated,
                                   std::span<arithmetic_row const> rows, std::string_view parsed,
                                   std::span<snapshot_writer::range const> assertion_ranges,
                                   hnf_cut const* hnf) const {
    if (rows.empty())
        throw std::length_error("arithmetic inference support was omitted");
    snapshot_writer terms(m_context, m_limit);
    std::string output = std::string("arithmetic {\"kind\":\"") + inference_name(kind) + "\",\"rows\":[";
    // R-ARITH-01. Derived weights are candidates for replay. Keep cut support separate from optional HNF weights.
    const auto index = append_rows(output, terms, rows, parsed, assertion_ranges, m_limit,
                                   kind == inference_kind::derived_bound);
    terms.append(conclusion);
    const auto suffix = ",\"conclusion\":{\"atom\":" + std::to_string(index) +
                        (negated ? ",\"negated\":true}" : ",\"negated\":false}");
    finish_arithmetic(output, terms, m_limit, end_rows, suffix);
    if (kind == inference_kind::integer_cut && hnf) {
        try {
            append_hnf(output, *hnf, m_limit);
        }
        catch (std::bad_alloc const&) {
            // All allocations precede mutation. Keep the base support packet.
        }
    }
    return output;
}

std::string typed_events::rewrite(expr const& before, expr const& after, std::string_view parsed,
                                  std::span<snapshot_writer::range const> assertion_ranges) const {
    snapshot_writer terms(m_context, m_limit);
    const auto root = terms.append(before);
    terms.append(after);
    // R-ARITH-04. Attribute only a unique byte-identical Parsed root.
    const auto origin = unique_assertion(parsed, assertion_ranges, terms.view(root));
    std::string output = "arithmetic {\"kind\":\"rewrite\"";
    finish_arithmetic(output, terms, m_limit, ",\"terms\":", origin);
    return output;
}
}
