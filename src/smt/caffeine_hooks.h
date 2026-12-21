#pragma once

#include <exception>

class ast_manager;
namespace smt {
class context;
class fingerprint;
}

namespace caffeine {
enum class outcome {
    complete,
    cancel,
    reentrant,
    resource_limit,
    instance_limit,
    inconsistent,
    satisfied,
    simplified_true,
    vetoed,
    requested,
    queued,
    deferred,
};

struct hooks {
    // smt.reduced_assertions, context::internalize_assertions after reduction.
    void (*snapshot)(smt::context const&, bool) noexcept = nullptr;
    // qi.queued, qi_queue::insert. qi.deferred and qi.disposition,
    // qi_queue::instantiate. Dispositions cover both queue overloads.
    void (*instance)(ast_manager&, smt::fingerprint const*, outcome) noexcept = nullptr;
    // qi.batch, qi_queue::instantiate with no arguments. The counts are
    // total, attempted, deferred, and remaining, in that order.
    void (*batch)(outcome, unsigned, unsigned, unsigned, unsigned) noexcept = nullptr;
    void (*fault)(char const*) noexcept = nullptr;
};

inline thread_local hooks observe;

class exit_guard {
    void (*m_fault)(char const*) noexcept = observe.fault;
    int m_exceptions = m_fault ? std::uncaught_exceptions() : 0;
    unsigned m_exits = 0;
protected:
    outcome m_reason = outcome::complete;
    bool valid() const noexcept {
        return m_exits == 1 && m_exceptions == std::uncaught_exceptions();
    }
public:
    void finish(outcome reason) noexcept {
        m_reason = reason;
        ++m_exits;
    }
    ~exit_guard() noexcept {
        if (!m_fault)
            return;
        if (m_exceptions != std::uncaught_exceptions())
            m_fault("solver unwound during observation (possible cancellation or resource exhaustion)");
        else if (m_exits == 0)
            m_fault("solver exit omitted its observation classification");
        else if (m_exits != 1)
            m_fault("solver exit has duplicate observation classifications");
    }
};

class batch_guard : public exit_guard {
    unsigned m_size;
public:
    unsigned attempted = 0;
    unsigned deferred = 0;

    explicit batch_guard(unsigned size) : m_size(size) {}
    ~batch_guard() noexcept {
        if (!observe.batch || !valid())
            return;
        if (attempted > m_size || deferred > m_size - attempted ||
            (m_reason == outcome::complete && attempted + deferred != m_size)) {
            if (observe.fault)
                observe.fault("inconsistent quantifier queue accounting");
            return;
        }
        observe.batch(m_reason, m_size, attempted, deferred, m_size - attempted - deferred);
    }
};
}
