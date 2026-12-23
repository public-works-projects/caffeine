#include "caffeine-z3/native/shim.h"

#include "close.h"
#include "snapshot.h"
#include "typed_events.h"
#include "api/api_context.h"
#include "api/z3.h"
#include "ast/ast_smt2_pp.h"
#include "ast/caffeine_preprocess.h"
#include "smt/caffeine_hooks.h"
#include "smt/fingerprints.h"
#include "solver/solver.h"

#include <atomic>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {
using caffeine::outcome;

std::atomic<bool> started = false;

constexpr size_t max_items = 8192;
constexpr size_t max_bytes = 4 * 1024 * 1024;

const char* name(outcome reason) {
    switch (reason) {
    case outcome::complete: return "complete";
    case outcome::cancel: return "cancel";
    case outcome::resource_limit: return "resource_limit";
    case outcome::instance_limit: return "instance_limit";
    case outcome::inconsistent: return "inconsistent";
    case outcome::satisfied: return "satisfied";
    case outcome::simplified_true: return "simplified_true";
    case outcome::vetoed: return "vetoed";
    case outcome::requested: return "requested";
    case outcome::queued: return "queued";
    case outcome::deferred: return "deferred";
    default: throw std::logic_error("invalid public observation outcome");
    }
}

struct capture {
    Z3_context context;
    ast_manager& owner;
    rust::Vec<rust::String>& assertions;
    rust::Vec<rust::String>& events;
    size_t snapshot_bytes = 0;
    size_t event_bytes = 0;
    bool recording = false;
    bool truncated = false;
    bool polymorphic = false;
    bool parsed_ranges_complete = false;
    std::vector<caffeine::snapshot_writer::range> parsed_ranges{};

    caffeine::typed_events typed() const {
        return {context, max_bytes - snapshot_bytes - event_bytes};
    }
    const char* error = nullptr;

    void event(const std::string& value) {
        if (events.size() >= max_items || value.size() > max_bytes - snapshot_bytes - event_bytes) {
            truncated = true;
            return;
        }
        event_bytes += value.size();
        events.push_back(rust::String(value));
    }

    void snapshot(const std::string& value) {
        // Required snapshots take priority over the optional trace. Keep a
        // prefix of events, even when the returned state grows during search.
        if (assertions.size() >= 3 || value.size() > max_bytes - snapshot_bytes)
            throw std::length_error("solver snapshot exceeds observation budget");
        snapshot_bytes += value.size();
        while (event_bytes > max_bytes - snapshot_bytes) {
            event_bytes -= events.back().size();
            events.truncate(events.size() - 1);
            truncated = true;
        }
        assertions.push_back(rust::String(value));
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
    if (!active || active->error)
        return;
    if (active->recording || (expected && expected != &active->owner)) {
        on_fault("solver observation entered the wrong context or reentered a callback");
        return;
    }
    active->recording = true;
    try {
        read(*active);
    }
    catch (caffeine::unsupported_snapshot_sort const&) {
        on_fault("snapshot cannot yet preserve sort parameters");
    }
    catch (...) {
        on_fault("exception while recording solver observation");
    }
    active->recording = false;
}

template <typename Read>
void record_event(ast_manager* expected, Read&& read) noexcept {
    if (active && !active->truncated)
        record(expected, [&](capture& state) {
            try { read(state); }
            catch (std::length_error const&) { state.truncated = true; }
        });
}

template <typename Item>
void record_snapshot(ast_manager& owner, unsigned count, Item&& item, bool parsed = false) noexcept {
    record(&owner, [&](capture& state) {
        caffeine::snapshot_writer writer(state.context, max_bytes - state.snapshot_bytes);
        for (unsigned i = 0; i < count; ++i) {
            auto range = writer.append(*item(i));
            if (parsed && i < max_items)
                state.parsed_ranges.push_back(range);
        }
        state.snapshot(writer.finish());
        if (parsed)
            state.parsed_ranges_complete = state.assertions.size() == 1 && state.parsed_ranges.size() == count;
        state.polymorphic |= writer.polymorphic();
    });
}

void on_parsed(ast_manager& owner, unsigned count, expr* const* formulas) noexcept {
    record_snapshot(owner, count, [&](unsigned i) { return formulas[i]; }, true);
}

void on_solver_snapshot(solver const& solver) noexcept {
    record_snapshot(solver.get_manager(), solver.get_num_assertions(),
                    [&](unsigned i) { return solver.get_assertion(i); });
}

void on_substitution(char const* action, ast_manager& owner, quantifier const& quant,
                     unsigned binder, expr const& term) noexcept {
    record_event(&owner, [&](capture& state) {
        const auto qid = quant.get_qid();
        if (binder >= quant.get_num_decls()) {
            on_fault("invalid observed quantifier binder");
            return;
        }
        if (state.polymorphic) {
            state.event(state.typed().replace(action, quant, binder, term));
            return;
        }
        if (qid.is_null() || qid.is_numerical())
            return;
        std::ostringstream display;
        display << action << " (" << ensure_quote(qid) << ' '
                << ensure_quote(quant.get_decl_name(binder)) << ' '
                << mk_ismt2_pp(const_cast<expr*>(&term), owner) << ')';
        state.event(display.str());
    });
}

void on_specialize(ast_manager& owner, expr const& original, expr const& instance,
                   polymorphism::substitution const& substitution) noexcept {
    record_event(&owner, [&](capture& state) {
        state.polymorphic = true;
        state.event(state.typed().specialize(original, instance, substitution));
    });
}

template <typename Format>
void record_arithmetic(ast_manager& owner, std::span<caffeine::arithmetic_row const> rows,
                       Format&& format) noexcept {
    record_event(&owner, [&](capture& state) {
        if (rows.empty() || state.assertions.empty()) {
            state.truncated = true;
            return;
        }
        const auto& parsed = state.assertions[0];
        const std::string_view source(parsed.data(), parsed.size());
        try {
            state.event(format(state.typed(), source, state.parsed_ranges));
        }
        catch (caffeine::unsupported_snapshot_sort const&) {
            // This hint cannot be represented. Other events can still fit.
            return;
        }
    });
}

void on_arithmetic_conflict(ast_manager& owner, std::span<caffeine::arithmetic_row const> rows) noexcept {
    record_arithmetic(owner, rows, [&](auto writer, auto source, auto const& ranges) {
        return writer.linear_conflict(rows, source, ranges);
    });
}

void on_arithmetic_inference(ast_manager& owner, caffeine::inference_kind kind, expr const& conclusion,
                             bool negated, std::span<caffeine::arithmetic_row const> rows,
                             caffeine::hnf_cut const* hnf) noexcept {
    record_arithmetic(owner, rows, [&](auto writer, auto source, auto const& ranges) {
        return writer.inference(kind, conclusion, negated, rows, source, ranges, hnf);
    });
}

void on_arithmetic_rewrite(ast_manager& owner, expr const& before, expr const& after) noexcept {
    if (!active || &active->owner != &owner)
        return;
    record_event(&owner, [&](capture& state) {
        std::string_view parsed;
        std::span<caffeine::snapshot_writer::range const> ranges;
        if (state.parsed_ranges_complete) {
            auto const& first = state.assertions[0];
            parsed = std::string_view(first.data(), first.size());
            ranges = state.parsed_ranges;
        }
        try {
            state.event(state.typed().rewrite(before, after, parsed, ranges));
        }
        catch (caffeine::unsupported_snapshot_sort const&) {
            // An optional rewrite outside the capture's supported sorts is skipped.
        }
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
    if (term.get_num_args() == 0 || (active && active->polymorphic))
        on_substitution("skolem", owner, quant, binder, term);
}

void on_instance(ast_manager& owner, smt::fingerprint const* fingerprint,
                 outcome reason) noexcept {
    record_event(&owner, [&](capture& state) {
        if (!fingerprint) {
            state.event(std::string(name(reason)) + " (anonymous)");
            return;
        }
        auto const* quant = static_cast<quantifier const*>(fingerprint->get_data());
        const auto count = fingerprint->get_num_args();
        if (count != quant->get_num_decls()) {
            on_fault("quantifier argument count mismatch");
            return;
        }
        if (state.polymorphic) {
            state.event(state.typed().instance(name(reason), *quant, *fingerprint));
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
        state.event(display.str());
    });
}

void on_batch(outcome reason, unsigned size, unsigned attempted,
              unsigned deferred, unsigned remaining) noexcept {
    if (size == 0 && reason == outcome::complete)
        return;
    record_event(nullptr, [&](capture& state) {
        std::ostringstream display;
        display << "batch (" << name(reason) << ' ' << size << ' ' << attempted
                << ' ' << deferred << ' ' << remaining << ')';
        state.event(display.str());
    });
}

struct context_handle {
    Z3_context value;
    ~context_handle() { if (value) Z3_del_context(value); }
};

struct observing {
    caffeine::audit_report report{on_fault};

    explicit observing(capture& state) {
        active = &state;
        caffeine::audit = &report;
        caffeine::observe = {on_instance, on_batch, on_specialize, on_arithmetic_conflict, on_arithmetic_inference};
        caffeine::preprocess = {on_parsed, on_der, on_skolem, on_arithmetic_rewrite};
    }

    ~observing() {
        caffeine::preprocess = {};
        caffeine::observe = {};
        caffeine::audit = nullptr;
        active = nullptr;
    }
};

rust::String solve_once(rust::Str input, rust::Vec<rust::String>& assertions,
                        rust::Vec<rust::String>& events) {
    const std::string query(input);
    if (query.find('\0') != std::string::npos)
        throw std::runtime_error("query contains a NUL byte");
    const auto rlimit = caffeine::close_rlimit(query);

    context_handle context{Z3_mk_context(nullptr)};
    if (!context.value)
        throw std::runtime_error("could not create Z3 context");
    Z3_set_error_handler(context.value, nullptr);
    capture state{context.value, mk_c(context.value)->m(), assertions, events};
    observing scope(state);
    const auto result = caffeine::solve_close(context.value, query.c_str(), rlimit, on_solver_snapshot);
    if (state.error)
        throw std::runtime_error(state.error);
    if (!scope.report.balanced())
        throw std::runtime_error("incomplete native exit accounting");
    if (assertions.size() != 3)
        throw std::runtime_error("incomplete close snapshots");
    if (state.truncated)
        state.events.push_back(rust::String("truncated (observation_limit)"));
    return rust::String(result);
}
}

rust::String solve_query(rust::Str input, rust::Vec<rust::String>& assertions,
                         rust::Vec<rust::String>& events) {
    if (started.exchange(true))
        throw std::runtime_error("Z3 worker already used");
    auto result = solve_once(input, assertions, events);
#ifdef __EMSCRIPTEN__
    // A browser session may have several open cases. Reuse the module only
    // after both the observation scope and the context have been destroyed.
    // An exception poisons this instance until the host replaces it.
    started.store(false);
#endif
    return result;
}
