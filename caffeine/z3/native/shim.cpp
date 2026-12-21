#include "caffeine-z3/native/shim.h"

#include "close.h"
#include "snapshot.h"
#include "api/api_context.h"
#include "api/z3.h"
#include "ast/ast_smt2_pp.h"
#include "ast/caffeine_preprocess.h"
#include "smt/caffeine_hooks.h"
#include "smt/fingerprints.h"
#include "smt/smt_context.h"
#include "solver/solver.h"

#include <atomic>
#include <charconv>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>

namespace {
using caffeine::outcome;

std::atomic<bool> started = false;

constexpr size_t max_items = 8192;
constexpr size_t max_bytes = 4 * 1024 * 1024;
constexpr std::string_view close_prefix = "; caffeine-close\n";

unsigned close_rlimit(std::string_view query) {
    query.remove_prefix(close_prefix.size());
    constexpr std::string_view prefix = "; rlimit ";
    if (!query.starts_with(prefix))
        return 1000000;
    query.remove_prefix(prefix.size());
    const auto eol = query.find('\n');
    if (eol == std::string_view::npos)
        throw std::runtime_error("missing newline after close rlimit");
    const auto* end = query.data() + eol;
    unsigned limit = 0;
    const auto parsed = std::from_chars(query.data(), end, limit);
    if (parsed.ec != std::errc{} || parsed.ptr != end || limit == 0)
        throw std::runtime_error("close rlimit must be a nonzero unsigned integer");
    return limit;
}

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
    Z3_context context;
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

template <typename Item>
void record_snapshot(ast_manager& owner, unsigned count, Item&& item) noexcept {
    record(&owner, [&](capture& state) {
        caffeine::snapshot_writer writer(state.context, max_bytes - state.bytes);
        for (unsigned i = 0; i < count; ++i)
            writer.append(*item(i));
        state.append(state.assertions, writer.finish());
    });
}

void on_parsed(ast_manager& owner, unsigned count, expr* const* formulas) noexcept {
    record_snapshot(owner, count, [&](unsigned i) { return formulas[i]; });
}

void on_solver_snapshot(solver const& solver) noexcept {
    record_snapshot(solver.get_manager(), solver.get_num_assertions(),
                    [&](unsigned i) { return solver.get_assertion(i); });
}

void on_substitution(char const* action, ast_manager& owner, quantifier const& quant,
                     unsigned binder, expr const& term) noexcept {
    record(&owner, [&](capture& state) {
        const auto qid = quant.get_qid();
        if (qid.is_null() || qid.is_numerical())
            return;
        if (binder >= quant.get_num_decls()) {
            on_fault("invalid observed quantifier binder");
            return;
        }
        std::ostringstream display;
        display << action << " (" << ensure_quote(qid) << ' '
                << ensure_quote(quant.get_decl_name(binder)) << ' '
                << mk_ismt2_pp(const_cast<expr*>(&term), owner) << ')';
        state.append(state.events, display.str());
    });
}

void on_der(ast_manager& owner, quantifier const& quant, unsigned binder,
            expr const& term) noexcept {
    on_substitution("der", owner, quant, binder, term);
}

void on_skolem(ast_manager& owner, quantifier const& quant, unsigned binder,
               app const& term) noexcept {
    // Witness suggestions require a constant. A generated function can
    // depend on enclosing binders and has no such interpretation here.
    if (term.get_num_args() == 0)
        on_substitution("skolem", owner, quant, binder, term);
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
    explicit observing(capture& state, bool close) {
        active = &state;
        caffeine::observe = {close ? nullptr : on_snapshot, on_instance, on_batch, on_fault};
        if (close)
            caffeine::preprocess = {on_parsed, on_der, on_skolem};
    }

    ~observing() {
        caffeine::preprocess = {};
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
    const bool close = query.starts_with(close_prefix);
    capture state{context.value, mk_c(context.value)->m(), assertions, events};
    observing scope(state, close);
    std::string close_result;
    const char* result;
    if (close) {
        close_result = caffeine::solve_close(
            context.value, query.c_str(), close_rlimit(query), on_solver_snapshot);
        result = close_result.c_str();
    }
    else
        result = Z3_eval_smtlib2_string(context.value, query.c_str());
    const auto code = Z3_get_error_code(context.value);
    if (state.error)
        throw std::runtime_error(state.error);
    if (code != Z3_OK)
        throw std::runtime_error(Z3_get_error_msg(context.value, code));
    if (close && assertions.size() != 3)
        throw std::runtime_error("incomplete close snapshots");
    if (!result)
        throw std::runtime_error("empty native response");
    if (state.truncated)
        state.events.push_back(rust::String("truncated (observation_limit)"));
    return rust::String(result);
}
