#pragma once

#include <span>
#include "ast/caffeine_preprocess.h"

class ast_manager;
namespace polymorphism { class substitution; }
namespace smt {
class fingerprint;
}

namespace caffeine {
enum class inference_kind;
struct arithmetic_row;
struct hnf_cut;

struct hooks {
    // qi.queued, qi_queue::insert. qi.deferred and qi.disposition,
    // qi_queue::instantiate. Dispositions cover both queue overloads.
    void (*instance)(ast_manager&, smt::fingerprint const*, outcome) noexcept = nullptr;
    // qi.batch, qi_queue::instantiate with no arguments. The counts are
    // total, attempted, deferred, and remaining, in that order.
    void (*batch)(outcome, unsigned, unsigned, unsigned, unsigned) noexcept = nullptr;
    // poly.specialize, theory_polymorphism::assert_instances. Borrowed only
    // until the callback returns, including the original substitution map.
    void (*specialize)(ast_manager&, expr const&, expr const&,
                       polymorphism::substitution const&) noexcept = nullptr;
    // arith.linear_conflict, theory_lra's LP infeasibility path. Rows hold
    // either a SAT atom and its polarity, or the two sides of an equality.
    void (*arithmetic_conflict)(ast_manager&, std::span<arithmetic_row const>) noexcept = nullptr;
    // arith.derived_bound and arith.integer_cut, theory_lra before assignment.
    // The bool is the conclusion's polarity (true means negated). The
    // conclusion and row expressions are borrowed until the callback returns.
    // Cut rows carry unweighted support. The optional HNF derivation links
    // original LP weights to those rows. hnf_cutter::create_cut records them
    // before explanation flattening, within check_lia's scoped capture.
    // An empty span marks trace truncation.
    void (*arithmetic_inference)(ast_manager&, inference_kind, expr const&, bool,
                                 std::span<arithmetic_row const>, hnf_cut const*) noexcept = nullptr;
};

inline thread_local hooks observe;

class batch_guard : public exit_guard {
    unsigned m_size;
    unsigned m_attempted = 0;
    unsigned m_deferred = 0;

public:
    explicit batch_guard(unsigned size) noexcept : exit_guard(site::qi_batch), m_size(size) {}
    void attempt() noexcept { if (*this) ++m_attempted; }
    void defer() noexcept { if (*this) ++m_deferred; }
    ~batch_guard() noexcept {
        if (!valid())
            return;
        if (m_attempted > m_size || m_deferred > m_size - m_attempted ||
            (m_reason == outcome::complete && m_attempted + m_deferred != m_size)) {
            fault("inconsistent quantifier queue accounting");
            return;
        }
        if (observe.batch)
            observe.batch(m_reason, m_size, m_attempted, m_deferred, m_size - m_attempted - m_deferred);
    }
};
}
