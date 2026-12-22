#include "typed_events.h"

#include "ast/polymorphism_util.h"
#include "smt/fingerprints.h"

namespace caffeine {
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
}
