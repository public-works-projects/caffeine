#include "caffeine-z3/native/shim.h"

#include "api/api_context.h"
#include "api/z3.h"
#include "ast/ast_smt2_pp.h"
#include "smt/caffeine_hooks.h"
#include "smt/fingerprints.h"
#include "smt/smt_context.h"

#include <atomic>
#include <sstream>
#include <stdexcept>
#include <string>

namespace {
using caffeine::outcome;

std::atomic<bool> started = false;

constexpr size_t max_items = 8192;
constexpr size_t max_bytes = 4 * 1024 * 1024;

const char* name(outcome reason) {
    switch (reason) {
    case outcome::complete: return "complete";
    case outcome::cancel: return "cancel";
    case outcome::reentrant: return "reentrant";
    case outcome::resource_limit: return "resource_limit";
    case outcome::instance_limit: return "instance_limit";
    case outcome::inconsistent: return "inconsistent";
    case outcome::satisfied: return "satisfied";
    case outcome::simplified_true: return "simplified_true";
    case outcome::vetoed: return "vetoed";
    case outcome::requested: return "requested";
    case outcome::queued: return "queued";
    case outcome::deferred: return "deferred";
    }
    throw std::logic_error("invalid observation outcome");
}

struct capture {
    ast_manager& owner;
    rust::Vec<rust::String>& assertions;
    rust::Vec<rust::String>& events;
    size_t bytes = 0;
    bool captured = false;
    bool recording = false;
    bool truncated = false;
    const char* error = nullptr;

    void append(rust::Vec<rust::String>& output, const std::string& value) {
        if (output.size() >= max_items || value.size() > max_bytes - bytes) {
            truncated = true;
            return;
        }
        bytes += value.size();
        output.push_back(rust::String(value));
    }
};

thread_local capture* active = nullptr;

void on_fault(const char* error) noexcept {
    if (active && !active->error)
        active->error = error;
}

// Observe borrowed objects synchronously and retain only formatted bytes.
template <typename Read>
void record(ast_manager* expected, Read&& read) noexcept {
    if (!active || active->error || active->truncated)
        return;
    if (active->recording || (expected && expected != &active->owner)) {
        on_fault("solver observation entered the wrong context or reentered a callback");
        return;
    }
    active->recording = true;
    try {
        read(*active);
    }
    catch (...) {
        on_fault("exception while recording solver observation");
    }
    active->recording = false;
}

void on_snapshot(smt::context const& context, bool inconsistent) noexcept {
    const auto count = context.get_num_asserted_formulas();
    record(&context.get_manager(), [&](capture& state) {
        if (state.captured)
            return;
        state.captured = true;
        const auto kind = inconsistent ? "inconsistent " : "reduced ";
        state.append(state.events, std::string("snapshot (") + kind + std::to_string(count) + ")");
        for (unsigned i = 0; i < count && !state.truncated; ++i) {
            std::ostringstream display;
            // The SMT-LIB printer allocates format nodes in the format manager.
            display << mk_ismt2_pp(context.get_asserted_formula(i), state.owner);
            state.append(state.assertions, display.str());
        }
    });
}

void on_instance(ast_manager& owner, smt::fingerprint const* fingerprint,
                 outcome reason) noexcept {
    record(&owner, [&](capture& state) {
        if (!fingerprint) {
            state.append(state.events, std::string(name(reason)) + " (anonymous)");
            return;
        }
        auto const* quant = static_cast<quantifier const*>(fingerprint->get_data());
        const auto count = fingerprint->get_num_args();
        if (count != quant->get_num_decls()) {
            on_fault("quantifier argument count mismatch");
            return;
        }
        std::ostringstream display;
        const auto qid = quant->get_qid();
        display << name(reason) << " ("
                << (qid.is_null() || qid.is_numerical() ? "anonymous" : ensure_quote(qid));
        // cached_var_subst uses var_subst's standard order. The last array
        // element substitutes de Bruijn slot zero.
        for (unsigned i = 0; i < count; ++i)
            display << ' ' << mk_ismt2_pp(fingerprint->get_arg(i)->get_expr(), owner);
        display << ')';
        state.append(state.events, display.str());
    });
}

void on_batch(outcome reason, unsigned size, unsigned attempted,
              unsigned deferred, unsigned remaining) noexcept {
    if (size == 0 && reason == outcome::complete)
        return;
    record(nullptr, [&](capture& state) {
        std::ostringstream display;
        display << "batch (" << name(reason) << ' ' << size << ' ' << attempted
                << ' ' << deferred << ' ' << remaining << ')';
        state.append(state.events, display.str());
    });
}

struct context_handle {
    Z3_context value;
    ~context_handle() { if (value) Z3_del_context(value); }
};

struct observing {
    explicit observing(capture& state) {
        active = &state;
        caffeine::observe = {on_snapshot, on_instance, on_batch, on_fault};
    }

    ~observing() {
        caffeine::observe = {};
        active = nullptr;
    }
};
}

rust::String solve_query(rust::Str input, rust::Vec<rust::String>& assertions,
                         rust::Vec<rust::String>& events) {
    if (started.exchange(true))
        throw std::runtime_error("Z3 worker already used");
    const std::string query(input);
    if (query.find('\0') != std::string::npos)
        throw std::runtime_error("query contains a NUL byte");

    context_handle context{Z3_mk_context(nullptr)};
    if (!context.value)
        throw std::runtime_error("could not create Z3 context");
    Z3_set_error_handler(context.value, nullptr);
    capture state{mk_c(context.value)->m(), assertions, events};
    observing scope(state);
    const auto* result = Z3_eval_smtlib2_string(context.value, query.c_str());
    const auto code = Z3_get_error_code(context.value);
    if (state.error)
        throw std::runtime_error(state.error);
    if (code != Z3_OK)
        throw std::runtime_error(Z3_get_error_msg(context.value, code));
    if (!result)
        throw std::runtime_error("empty native response");
    if (state.truncated)
        state.events.push_back(rust::String("truncated (observation_limit)"));
    return rust::String(result);
}
