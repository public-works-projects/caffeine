#include "typed_events.h"

#include "ast/polymorphism_util.h"
#include "smt/caffeine_arithmetic.h"
#include "smt/fingerprints.h"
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

void append_row(std::string& output, arithmetic_row const& row, unsigned& term_index,
                std::string const& origin) {
    if (term_index)
        output += ',';
    output += "{\"coefficient\":\"" + row.coefficient.to_string() + '"';
    if (row.rhs) {
        output += ",\"lhs\":" + std::to_string(term_index++);
        output += ",\"rhs\":" + std::to_string(term_index++);
    }
    else {
        output += ",\"atom\":" + std::to_string(term_index++);
        output += row.negated ? ",\"negated\":true" : ",\"negated\":false";
    }
    output += origin + '}';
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
    unsigned index = 0;
    for (auto const& row : rows) {
        if (row.coefficient.bitsize() > 4096)
            throw std::length_error("arithmetic coefficient exceeds observation limit");
        auto lhs = terms.append(*row.lhs);
        auto rhs = row.rhs ? terms.append(*row.rhs) : snapshot_writer::range{0, 0};
        auto origin = exact_assertion(parsed, assertion_ranges, assertion_prefix(row), terms.view(lhs), terms.view(rhs));
        append_row(output, row, index, origin);
        if (output.size() > m_limit)
            throw std::length_error("arithmetic observations exceed observation limit");
    }
    auto captured = terms.finish();
    constexpr std::string_view end_rows = "],\"terms\":";
    if (output.size() + end_rows.size() + captured.size() + 1 > m_limit)
        throw std::length_error("arithmetic observations exceed observation limit");
    return output + std::string(end_rows) + captured + '}';
}
}
