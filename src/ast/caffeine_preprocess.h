#pragma once

#include <array>
#include <cstddef>
#include <exception>

class ast_manager;
class expr;
class quantifier;
class app;

namespace caffeine {
enum class site {
    der_pass,
    der_apply,
    skolem_cache,
    skolem_process,
    qi_insert,
    qi_batch,
    qi_instance,
    poly_assert,
    arith_linear_conflict,
    arith_derived_bound,
    arith_integer_cut,
    arith_rewrite,
    count,
};

enum class outcome {
    complete,
    cancel,
    resource_limit,
    instance_limit,
    inconsistent,
    satisfied,
    simplified_true,
    vetoed,
    requested,
    queued,
    deferred,
    unsupported_kind,
    unit_true,
    unit_false,
    no_candidates,
    rejected_candidates,
    substituted,
    cached,
    skolem_constants,
    skolem_functions,
    preprocess_disabled,
    count,
};

struct audit_report {
    struct tally {
        std::size_t entered = 0;
        std::size_t exited = 0;
        std::array<std::size_t, static_cast<std::size_t>(outcome::count)> outcomes{};
    };

    void (*fault)(char const*) noexcept = nullptr;
    std::array<tally, static_cast<std::size_t>(site::count)> sites{};
    std::size_t failures = 0;

    tally& at(site s) noexcept { return sites[static_cast<std::size_t>(s)]; }
    tally const& at(site s) const noexcept { return sites[static_cast<std::size_t>(s)]; }

    bool balanced() const noexcept {
        if (failures)
            return false;
        for (auto const& t : sites)
            if (t.entered != t.exited)
                return false;
        return true;
    }
};

inline thread_local audit_report* audit = nullptr;

class exit_guard {
    audit_report* m_audit = audit;
    site m_site;
    int m_exceptions = m_audit ? std::uncaught_exceptions() : 0;
    unsigned m_exits = 0;
protected:
    outcome m_reason = outcome::complete;
    bool valid() const noexcept {
        return m_audit && m_exits == 1 && m_exceptions == std::uncaught_exceptions();
    }
    void fault(char const* message) const noexcept {
        if (m_audit) {
            ++m_audit->failures;
            if (m_audit->fault)
                m_audit->fault(message);
        }
    }
public:
    explicit exit_guard(site s) noexcept : m_site(s) {
        if (m_audit)
            ++m_audit->at(s).entered;
    }
    exit_guard(exit_guard const&) = delete;
    exit_guard& operator=(exit_guard const&) = delete;
    explicit operator bool() const noexcept { return m_audit != nullptr; }

    void finish(outcome reason) noexcept {
        if (m_audit) {
            m_reason = reason;
            ++m_exits;
        }
    }
    ~exit_guard() noexcept {
        if (!m_audit)
            return;
        if (m_exceptions != std::uncaught_exceptions())
            fault("solver unwound during observation (possible cancellation or resource exhaustion)");
        else if (m_exits == 0)
            fault("solver exit omitted its observation classification");
        else if (m_exits != 1)
            fault("solver exit has duplicate observation classifications");
        else {
            auto& t = m_audit->at(m_site);
            ++t.exited;
            ++t.outcomes[static_cast<std::size_t>(m_reason)];
        }
    }
};

// Observers borrow the actual solver objects only for the call.
struct preprocessing_hooks {
    void (*parsed)(ast_manager&, unsigned, expr* const*) noexcept = nullptr;
    void (*der)(ast_manager&, quantifier const&, unsigned, expr const&) noexcept = nullptr;
    void (*skolem)(ast_manager&, quantifier const&, unsigned, app const&) noexcept = nullptr;
    // Whole assertion before and after rewriting an integer comparison.
    void (*arithmetic_rewrite)(ast_manager&, expr const&, expr const&) noexcept = nullptr;
};

inline thread_local preprocessing_hooks preprocess;
}
