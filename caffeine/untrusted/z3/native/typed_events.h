#pragma once

#include "snapshot.h"

namespace polymorphism { class substitution; }
namespace smt { class fingerprint; }

namespace caffeine {
enum class inference_kind;
struct arithmetic_row;
struct hnf_cut;

// Format only while borrowed. Each expression vector carries its own
// declaration metadata, even when the other vector has different ranks.
class typed_events {
    Z3_context m_context;
    std::size_t m_limit;
    std::string one(expr const& term) const;

public:
    typed_events(Z3_context context, std::size_t limit): m_context(context), m_limit(limit) {}
    std::string specialize(expr const& original, expr const& instance,
                           polymorphism::substitution const& substitution) const;
    std::string replace(char const* action, quantifier const& quant, unsigned binder,
                        expr const& term) const;
    std::string instance(char const* action, quantifier const& quant,
                         smt::fingerprint const& fingerprint) const;
    std::string linear_conflict(std::span<arithmetic_row const> rows, std::string_view parsed,
                                std::span<snapshot_writer::range const> assertion_ranges) const;
    std::string inference(inference_kind kind, expr const& conclusion, bool negated,
                          std::span<arithmetic_row const> rows, std::string_view parsed,
                          std::span<snapshot_writer::range const> assertion_ranges,
                          hnf_cut const* hnf) const;
    // Supply all Parsed root ranges, or an empty span to omit attribution.
    std::string rewrite(expr const& before, expr const& after, std::string_view parsed,
                        std::span<snapshot_writer::range const> assertion_ranges) const;
};
}
