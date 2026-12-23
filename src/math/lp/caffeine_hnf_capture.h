#pragma once

#include "math/lp/caffeine_hnf.h"
#include "math/lp/lar_solver.h"
#include <string_view>

namespace caffeine {
namespace hnf_detail {
constexpr unsigned max_rows = 32;

inline bool matches_rhs(rational const& rhs, rational const& oriented, bool upper) {
    if (!rhs.is_small() || !oriented.is_small())
        return false;
    if (upper || rhs.is_zero())
        return rhs == oriented;
    // Compare the selected lower bound's sign-flipped RHS without creating
    // another rational in Z3's arithmetic allocator.
    auto direct = rhs.to_string();
    auto reversed = oriented.to_string();
    if (direct.starts_with('-'))
        return std::string_view(direct).substr(1) == reversed;
    return reversed.starts_with('-') && std::string_view(reversed).substr(1) == direct;
}

inline bool add_premise(hnf_cut& cut, lp::lar_solver const& solver, lp::lar_term const& term,
                        u_dependency const* dependency, rational const& rhs, bool upper,
                        rational const& weight) {
    if (weight.is_zero())
        return true;
    if (!weight.is_pos() || !weight.is_small() || !dependency || !dependency->is_leaf())
        return false;
    auto index = dependency->leaf_value();
    if (!solver.constraints().valid_index(index))
        return false;
    auto const& original = solver.constraints()[index];
    if (original.dep() != dependency || !original.is_active() || original.is_auxiliary() ||
        original.column() != term.j() || !original.bound_eps().is_zero() ||
        (original.kind() != (upper ? lp::LE : lp::GE) && original.kind() != lp::EQ) ||
        !matches_rhs(original.rhs(), rhs, upper))
        return false;
    cut.premises.push_back({index, hnf_cut::premise::unlinked, upper, weight.to_string()});
    return true;
}
}

// The caller passes original matrix row data and the selected basis in their
// live scopes. The dependency vector has already been shrunk to this basis.
inline void capture_hnf(lp::lar_solver const& solver, svector<unsigned> const& basis,
                        vector<lp::lar_term const*> const& terms, vector<bool> const& upper,
                        vector<rational> const& rhs, ptr_vector<u_dependency> const& dependencies,
                        vector<rational> const& weights, rational const& before,
                        rational const& after) noexcept {
    auto* out = hnf_scope::get(solver);
    if (!out || dependencies.empty() || dependencies.size() > hnf_detail::max_rows ||
        dependencies.size() != basis.size() || weights.size() < basis.size() ||
        terms.size() != upper.size() || terms.size() != rhs.size() ||
        !before.is_small() || !after.is_small())
        return;
    try {
        hnf_cut candidate;
        for (unsigned i = 0; i < dependencies.size(); ++i) {
            unsigned source = basis.size() == terms.size() ? i : basis[i];
            if (source >= terms.size() || !hnf_detail::add_premise(
                    candidate, solver, *terms[source], dependencies[i], rhs[source], upper[source], weights[i]))
                return;
        }
        if (candidate.premises.empty())
            return;
        candidate.pre_floor = before.to_string();
        candidate.floor = after.to_string();
        *out = std::move(candidate);
    }
    catch (...) {
        // The optional derivation cannot suppress the ordinary cut event.
    }
}
}
