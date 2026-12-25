#pragma once

// Arithmetic fixtures use the including live harness.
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
    const auto event = std::find_if(cut.inferences.begin(), cut.inferences.end(), [](auto const& e) {
        return e.kind == inference_kind::integer_cut;
    });
    require(event != cut.inferences.end(), "missing HNF cut");
    require(event->packet.find("\"pre_floor\":\"2/3\",\"floor\":\"0\"") != std::string::npos,
            "missing exact HNF tightening");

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

void arithmetic_rewrite_paths() {
    const std::pair<char const*, std::string_view> cases[] = {
        {R"(
(declare-const x Int)
(assert (= (* 2 x) 1))
)", "unsat\n"},
        {R"(
(declare-const x Int)
(declare-const y Int)
(assert (= (+ (* 2 x) (* 2 y)) 1))
)", "unsat\n"},
        {R"(
(declare-const x Int)
(assert (>= (* (- 2) x) (- 3)))
)", "sat\n"},
        {R"(
(declare-const x Int)
(assert (= (* 2 x) (+ x x)))
)", "sat\n"},
    };
    for (auto const& [script, verdict] : cases) {
        const auto r = compare(script, verdict);
        require(r.count(site::arith_rewrite, outcome::complete) == 1, "expected one eligible rewrite");
        require(r.rewrites.size() == 1, "missing whole arithmetic rewrite callback");
        require(r.rewrites.front().starts_with("arithmetic {\"kind\":\"rewrite\""),
                "wrong arithmetic rewrite event kind");
    }
    const auto nested = compare(R"(
(declare-const x Int)
(declare-const flag Bool)
(assert (or (= (* 2 x) 1) flag))
)", "sat\n");
    require(nested.count(site::arith_rewrite, outcome::unsupported_kind) > 0,
            "no nested-only rewrite refusal");
    require(nested.rewrites.empty(), "arithmetic subterm was reported as a whole rewrite");
}

void direct_arithmetic_rewrite_exits() {
    context z3;
    Z3_set_error_handler(z3.value, nullptr);
    run r;
    r.context = z3.value;
    scope observe(r, true);
    auto& manager = mk_c(z3.value)->m();
    const auto parsed = Z3_parse_smtlib2_string(z3.value, R"(
(declare-const x Int)
(assert true)
(assert (= (* 2 x) 1))
)", 0, nullptr, nullptr, 0, nullptr, nullptr);
    require(parsed && Z3_ast_vector_size(z3.value, parsed) == 2,
            "could not parse the direct arithmetic rewrite inputs");
    expr_ref truth(to_expr(Z3_ast_vector_get(z3.value, parsed, 0)), manager);
    expr_ref parity(to_expr(Z3_ast_vector_get(z3.value, parsed, 1)), manager);
    params_ref params;
    smt_params modes(params);
    asserted_formulas formulas(manager, modes, params);
    modes.m_preprocess = false;
    formulas.assert_expr(parity);
    require(!formulas.inconsistent(), "a disabled rewriter simplified the parity assertion");
    formulas.reset();
    modes.m_preprocess = true;
    formulas.assert_expr(truth);
    formulas.assert_expr(parity);
    require(formulas.inconsistent(), "expected the rewrite to false");
    formulas.assert_expr(parity);
    require(r.audit.balanced(), "unclassified arithmetic rewrite exit");
    require(r.count(site::arith_rewrite, outcome::preprocess_disabled) == 1, "missing disabled exit");
    require(r.count(site::arith_rewrite, outcome::unit_true) == 1, "missing true input exit");
    require(r.count(site::arith_rewrite, outcome::inconsistent) == 1, "missing inconsistent exit");
    require(r.rewrites.size() == 1, "an early exit triggered the arithmetic rewrite callback");
}
