#pragma once

#include "snapshot.h"

namespace polymorphism { class substitution; }
namespace smt { class fingerprint; }

namespace caffeine {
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
};
}
