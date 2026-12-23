#pragma once

#include <limits>
#include <string>
#include <vector>

namespace lp { class lar_solver; }

namespace caffeine {
// Keep only bounded host data across the LP result and SAT atom construction.
struct hnf_cut {
    struct premise {
        static constexpr unsigned unlinked = std::numeric_limits<unsigned>::max();
        unsigned constraint;
        unsigned support;
        bool upper;
        std::string coefficient;
    };
    std::vector<premise> premises;
    std::string pre_floor;
    std::string floor;
};

class hnf_scope {
    inline static thread_local hnf_scope* active = nullptr;
    hnf_scope* previous;
    lp::lar_solver const& owner;
    hnf_cut* result;

public:
    hnf_scope(lp::lar_solver const& owner, hnf_cut* result) noexcept :
        previous(active), owner(owner), result(result) {
        active = this;
    }
    hnf_scope(hnf_scope const&) = delete;
    hnf_scope& operator=(hnf_scope const&) = delete;
    ~hnf_scope() { active = previous; }

    static hnf_cut* get(lp::lar_solver const& solver) noexcept {
        return active && &active->owner == &solver ? active->result : nullptr;
    }
};
}
