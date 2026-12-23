#include "close.h"
#include "typed_events.h"

#include "api/api_context.h"
#include "ast/ast.h"
#include "ast/rewriter/der.h"
#include "smt/caffeine_arithmetic.h"
#include "smt/caffeine_hooks.h"
#include "solver/solver.h"

#include <algorithm>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {
using caffeine::outcome;
using caffeine::site;
using caffeine::inference_kind;

struct inference {
    inference_kind kind;
    std::string packet;
};

struct run {
    caffeine::audit_report audit;
    std::array<std::size_t, static_cast<std::size_t>(outcome::count)> instances{};
    std::array<std::size_t, static_cast<std::size_t>(outcome::count)> batches{};
    std::string result;
    std::vector<unsigned> assertion_ids;
    std::vector<unsigned> ast_counts;
    std::vector<std::string> recycled_ids;
    unsigned substitutions = 0;
    unsigned constants = 0;
    unsigned functions = 0;
    Z3_context context = nullptr;
    std::vector<std::string> specializations;
    std::vector<std::string> linear_conflicts;
    std::vector<inference> inferences;
    std::size_t deferred_in_batches = 0;

    std::size_t count(site s, outcome o) const {
        return audit.at(s).outcomes[static_cast<std::size_t>(o)];
    }
};

thread_local run* current = nullptr;

void on_der(ast_manager&, quantifier const&, unsigned, expr const&) noexcept {
    ++current->substitutions;
}

void on_skolem(ast_manager&, quantifier const&, unsigned, app const& term) noexcept {
    if (term.get_num_args() == 0)
        ++current->constants;
    else
        ++current->functions;
}

void on_instance(ast_manager&, smt::fingerprint const*, outcome reason) noexcept {
    ++current->instances[static_cast<std::size_t>(reason)];
}

void on_specialize(ast_manager&, expr const& original, expr const& instance,
                   polymorphism::substitution const& sub) noexcept {
    try {
        caffeine::typed_events writer(current->context, 65536);
        current->specializations.push_back(writer.specialize(original, instance, sub));
    }
    catch (...) {
        ++current->audit.failures;
    }
}

void on_arithmetic_conflict(ast_manager&, std::span<caffeine::arithmetic_row const> rows) noexcept {
    try {
        caffeine::typed_events writer(current->context, 65536);
        current->linear_conflicts.push_back(writer.linear_conflict(rows, {}, {}));
    }
    catch (...) {
        ++current->audit.failures;
    }
}

void on_arithmetic_inference(ast_manager&, inference_kind kind, expr const& conclusion, bool negated,
                             std::span<caffeine::arithmetic_row const> rows) noexcept {
    try {
        caffeine::typed_events writer(current->context, 65536);
        current->inferences.push_back({kind, rows.empty() ? std::string{} :
            writer.inference(kind, conclusion, negated, rows, "", {})});
    }
    catch (...) {
        ++current->audit.failures;
    }
}

void on_batch(outcome reason, unsigned, unsigned, unsigned deferred, unsigned) noexcept {
    ++current->batches[static_cast<std::size_t>(reason)];
    current->deferred_in_batches += deferred;
}

void snapshot(solver const& solver) noexcept {
    try {
        current->assertion_ids.push_back(solver.get_num_assertions());
        for (unsigned i = 0; i < solver.get_num_assertions(); ++i)
            current->assertion_ids.push_back(solver.get_assertion(i)->get_id());
        // Read the allocator state at the same boundaries without creating terms.
        auto& manager = solver.get_manager();
        current->ast_counts.push_back(manager.get_num_asts());
        std::ostringstream ids;
        manager.display_free_ids(ids);
        current->recycled_ids.push_back(ids.str());
    }
    catch (...) {
        ++current->audit.failures;
    }
}

struct scope {
    scope(run& r, bool observing) {
        current = &r;
        if (observing) {
            caffeine::audit = &r.audit;
            caffeine::preprocess.der = on_der;
            caffeine::preprocess.skolem = on_skolem;
            caffeine::observe = {on_instance, on_batch, on_specialize, on_arithmetic_conflict,
                                 on_arithmetic_inference};
        }
    }
    ~scope() {
        current = nullptr;
        caffeine::preprocess = {};
        caffeine::observe = {};
        caffeine::audit = nullptr;
    }
};

struct context {
    Z3_context value = Z3_mk_context(nullptr);
    ~context() { Z3_del_context(value); }
};

run solve(char const* script, bool observing) {
    context z3;
    Z3_set_error_handler(z3.value, nullptr);
    run r;
    r.context = z3.value;
    scope observe(r, observing);
    r.result = caffeine::solve_close(z3.value, script, 1000000, snapshot);
    return r;
}

void require(bool ok, char const* message) {
    if (!ok)
        throw std::runtime_error(message);
}

void check_queue_callbacks(run const& r) {
    const auto& inserted = r.audit.at(site::qi_insert).outcomes;
    const auto& entries = r.audit.at(site::qi_instance).outcomes;
    const auto deferred = static_cast<std::size_t>(outcome::deferred);
    for (std::size_t i = 0; i < r.instances.size(); ++i) {
        auto expected = inserted[i] + entries[i];
        if (i == deferred)
            expected += r.deferred_in_batches;
        require(r.instances[i] == expected, "QI callbacks did not match classified entries");
    }
    require(r.batches == r.audit.at(site::qi_batch).outcomes, "QI callbacks did not match classified batches");
}

run compare(char const* script, std::string_view verdict) {
    const auto disabled = solve(script, false);
    const auto active = solve(script, true);
    require(active.result.starts_with(verdict), "unexpected live verdict");
    require(active.result.find("(:rlimit-count ") != std::string::npos, "no resource counts compared");
    require(active.result == disabled.result, "observation changed verdict or resource count");
    require(active.assertion_ids == disabled.assertion_ids, "observation changed snapshot assertion ids");
    require(active.ast_counts == disabled.ast_counts, "observation changed snapshot AST counts");
    require(active.recycled_ids == disabled.recycled_ids, "observation changed recycled AST ids");
    require(active.audit.balanced() && disabled.audit.balanced(), "invalid live exit accounting");
    require(!active.assertion_ids.empty(), "no snapshots compared");
    check_queue_callbacks(active);
    check_queue_callbacks(disabled);
    return active;
}

void specialization_paths() {
    const auto r = compare(R"(
(declare-sort U 0)
(declare-sort V 0)
(declare-type-var A)
(declare-const seed A)
(declare-fun p (A) Bool)
(assert (forall ((x A)) (! (or (not (= x seed)) (p x)) :qid rule)))
(assert (or (not (p (as seed U))) (not (p (as seed V)))))
)", "unsat\n");
    require(r.specializations.size() == 2, "expected two distinct ground instances after DER");
    require(r.count(site::poly_assert, outcome::complete) > 0, "missing polymorphism exit");
    for (auto const& e : r.specializations)
        require(e.starts_with("specialize {\"substitution\":[[{\"var\":\"A\"},"), "missing sort binding");
    require(r.specializations[0] != r.specializations[1], "distinct substitutions collapsed");
}

void arithmetic_paths() {
    const auto r = compare(R"(
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(assert (>= x (+ (* 2 y) 2)))
(assert (>= y (+ (* 3 z) 2)))
(assert (>= (* 6 z) (- x 5)))
)", "unsat\n");
    require(r.count(site::arith_linear_conflict, outcome::complete) > 0, "missing linear conflict exit");
    require(r.linear_conflicts.size() == 1, "expected one observed linear conflict");
    require(r.linear_conflicts[0].find("\"coefficient\":\"2\"") != std::string::npos,
            "missing the non-unit multiplier from the LP row");
}

void check_inference(run const& r, inference_kind kind, site source, std::string_view header) {
    const auto count = [&](bool omitted) {
        return static_cast<std::size_t>(std::count_if(r.inferences.begin(), r.inferences.end(),
            [&](inference const& event) { return event.kind == kind && event.packet.empty() == omitted; }));
    };
    require(count(false) == r.count(source, outcome::complete), "inference capture count differs from audit");
    require(count(true) == r.count(source, outcome::resource_limit),
            "omitted inference count differs from audit");
    require(count(false) > 0, "expected a captured arithmetic inference");
    for (auto const& event : r.inferences)
        if (event.kind == kind && !event.packet.empty())
            require(event.packet.starts_with(header), "wrong arithmetic event kind");
}

void arithmetic_inference_paths() {
    const auto derived = compare(R"(
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(declare-const flag Bool)
(assert (>= (- x (* 2 y)) 2))
(assert (>= y (+ (* 3 z) 2)))
(assert (or (>= (- x (* 6 z)) 6) flag))
)", "sat\n");
    check_inference(derived, inference_kind::derived_bound, site::arith_derived_bound,
                    "arithmetic {\"kind\":\"derived_bound\"");

    const auto cut = compare(R"(
(declare-const x Int)
(declare-const y Int)
(assert (= (+ (* 2 x) y) 1))
(assert (= (+ x (* 2 y)) 1))
(assert (>= (+ (* 4 x) (* 2 y)) 2))
)", "unsat\n");
    check_inference(cut, inference_kind::integer_cut, site::arith_integer_cut,
                    "arithmetic {\"kind\":\"integer_cut\"");

    const auto unsupported = compare(R"(
(declare-const x Int)
(declare-const y Int)
(declare-const flag Bool)
(assert (or (>= (+ (* x x) (* y y)) (- 1)) flag))
)", "sat\n");
    require(unsupported.count(site::arith_derived_bound, outcome::rejected_candidates) > 0,
            "no unsupported bound covered");
    require(unsupported.inferences.empty(), "unsupported bound triggered an inference callback");
}

void der_paths() {
    const auto reduced = compare(R"(
(declare-sort A 0)
(declare-fun P (A A) Bool)
(declare-const a A)
(assert (forall ((x A) (y A)) (! (or (not (= x a)) (not (= x y)) (P x y)) :qid h)))
(assert (not (P a a)))
)", "unsat\n");
    require(reduced.substitutions == 2, "repeated DER did not observe both substitutions");
    require(reduced.count(site::der_apply, outcome::substituted) == 2, "DER paths did not classify both passes");
    require(reduced.count(site::der_pass, outcome::no_candidates) > 0, "no DER no-candidate exit");
}

void direct_der_paths() {
    // Use the actual rewriter for branches the solver can simplify earlier.
    context z3;
    Z3_set_error_handler(z3.value, nullptr);
    run record;
    scope observe(record, true);
    ast_manager& manager = mk_c(z3.value)->m();
    Z3_ast_vector parsed = Z3_parse_smtlib2_string(z3.value, R"(
(declare-sort A 0)
(declare-fun P (A) Bool)
(declare-fun f (A) A)
(declare-const a A)
(assert (forall ((x A)) (or (not (= x (f x))) (P x))))
(assert (forall ((x A)) (not (= x a))))
(assert (exists ((x A)) (= x a)))
)", 0, nullptr, nullptr, 0, nullptr, nullptr);
    require(parsed && Z3_ast_vector_size(z3.value, parsed) == 3, "could not parse direct DER inputs");
    der reduce(manager);
    expr_ref output(manager);
    proof_ref proof(manager);
    for (unsigned i = 0; i < 3; ++i) {
        expr_ref input(to_expr(Z3_ast_vector_get(z3.value, parsed, i)), manager);
        require(is_quantifier(input), "direct DER input is not a quantifier");
        reduce(to_quantifier(input), output, proof);
        require(i == 0 ? input == output : i == 1 ? manager.is_false(output) : manager.is_true(output),
                "unexpected direct DER output");
    }
    require(record.audit.balanced(), "direct DER exit accounting failed");
    require(record.count(site::der_pass, outcome::rejected_candidates) == 1, "cyclic DER refusal not covered");
    require(record.count(site::der_pass, outcome::unit_true) == 1, "DER unit true not covered");
    require(record.count(site::der_pass, outcome::unit_false) == 1, "DER unit false not covered");
    require(record.substitutions == 0, "DER refusal or unit simplification reported a substitution");
}

void skolem_paths() {
    const auto r = compare(R"(
(declare-sort A 0)
(declare-fun P (A A) Bool)
(declare-fun Q (A) Bool)
(assert (forall ((x A)) (exists ((y A)) (! (P x y) :qid f))))
(assert (exists ((z A)) (! (Q z) :qid c)))
)", "sat\n");
    require(r.constants > 0 && r.functions > 0, "missing constant or function Skolem observation");
    require(r.count(site::skolem_process, outcome::skolem_constants) > 0, "no constant Skolem exit");
    require(r.count(site::skolem_process, outcome::skolem_functions) > 0, "no function Skolem exit");
}

constexpr auto chain = R"(
(declare-sort A 0)
(declare-fun f (A) A)
(declare-fun P (A) Bool)
(declare-const a A)
(assert (forall ((x A)) (! (=> (P x) (P (f x))) :pattern ((P x)) :qid step)))
(assert (P a))
(assert (not (P (f (f a)))))
)";

void queue_paths() {
    const auto r = compare(chain, "unsat\n");
    require(r.count(site::qi_insert, outcome::queued) > 0, "no queue admission covered");
    require(r.count(site::qi_batch, outcome::complete) > 0, "no complete queue batch covered");
    require(r.count(site::qi_instance, outcome::requested) == 2, "expected two requests");
    require(r.count(site::qi_instance, outcome::satisfied) > 0, "no satisfied instance covered");
}

bool veto(void* n, Z3_solver_callback, Z3_ast, Z3_ast) {
    ++*static_cast<unsigned*>(n);
    return false;
}

void queue_veto() {
    context z3;
    Z3_set_error_handler(z3.value, nullptr);
    run r;
    scope observe(r, true);
    unsigned rejected = 0;
    const auto solver = Z3_mk_simple_solver(z3.value);
    require(solver != nullptr, "could not create veto test solver");
    Z3_solver_inc_ref(z3.value, solver);
    const auto params = Z3_mk_params(z3.value);
    Z3_params_inc_ref(z3.value, params);
    Z3_params_set_bool(z3.value, params, Z3_mk_string_symbol(z3.value, "auto_config"), false);
    Z3_params_set_bool(z3.value, params, Z3_mk_string_symbol(z3.value, "mbqi"), false);
    Z3_params_set_uint(z3.value, params, Z3_mk_string_symbol(z3.value, "rlimit"), 10000);
    Z3_solver_set_params(z3.value, solver, params);
    Z3_params_dec_ref(z3.value, params);
    Z3_solver_propagate_init(z3.value, solver, &rejected,
        [](void*, Z3_solver_callback) {}, [](void*, Z3_solver_callback, unsigned) {},
        [](void* n, Z3_context) { return n; });
    Z3_solver_propagate_on_binding(z3.value, solver, veto);
    Z3_solver_from_string(z3.value, solver, chain);
    require(Z3_get_error_code(z3.value) == Z3_OK, "could not configure the veto test solver");
    Z3_solver_check(z3.value, solver);
    require(Z3_get_error_code(z3.value) == Z3_OK, "native veto test failed");
    Z3_solver_dec_ref(z3.value, solver);
    require(r.audit.balanced(), "veto exit accounting failed");
    require(rejected > 0 && r.count(site::qi_instance, outcome::vetoed) == rejected, "unclassified veto");
    require(r.count(site::qi_instance, outcome::requested) == 0, "veto recorded as an internalization request");
    check_queue_callbacks(r);
}
}

int main() {
    try {
        der_paths();
        direct_der_paths();
        skolem_paths();
        queue_paths();
        queue_veto();
        specialization_paths();
        arithmetic_paths();
        arithmetic_inference_paths();
    }
    catch (std::exception const& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
