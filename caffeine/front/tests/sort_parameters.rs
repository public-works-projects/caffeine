//! R-SORT-01. Explicit sort actuals specialize the entire checked scheme.
#![forbid(unsafe_code)]

use caffeine_front::parser::parse;
use caffeine_kernel::{CheckFailure, Report, check, check_detailed};
use serde_json::Value;

const EXAMPLE: &str = include_str!("../../examples/polymorphic.caf");

fn accepted(source: &str) -> Vec<Report> {
    let doc = parse(source).unwrap_or_else(|error| panic!("{source}\n{error:?}"));
    check(&doc.decls, None).unwrap_or_else(|error| panic!("{source}\n{error:?}"))
}

fn rejected(source: &str) {
    if let Ok(doc) = parse(source) {
        assert!(
            matches!(
                check_detailed(&doc.decls, None),
                Err(CheckFailure::Rejected(_))
            ),
            "expected a source rejection for:\n{source}"
        );
    }
}

fn open(source: &str) {
    let doc = parse(source).unwrap();
    assert!(
        matches!(check_detailed(&doc.decls, None), Err(CheckFailure::Open(_))),
        "expected an unproved sorted goal:\n{source}"
    );
}

#[test]
fn a_scheme_can_be_replayed_at_rigid_and_ground_sorts_without_a_solver() {
    let reports = accepted(EXAMPLE);
    let seeded = reports
        .iter()
        .find(|report| report.name == "seeded")
        .unwrap();
    assert!(seeded.statement.starts_with("[A] "), "{seeded:?}");
    for name in ["seeded", "integer", "boolean"] {
        let report = reports.iter().find(|report| report.name == name).unwrap();
        assert_eq!(report.axioms, ["id"]);
    }
    open(&EXAMPLE.replace("    use id[Int](n)\n", ""));
    open(&EXAMPLE.replace("use seeded[Bool]", "use seeded[Int]"));
}

const PAIRS: &str = "predicate related[A, B](A, B)
spec base[A, B](x: A, y: B) { related[A, B](x, y) }
postulate base
spec swap[A, B](x: A, y: B) { related[B, A](y, x) }
proof swap {
    use base[B, A](y, x)
    close
}
spec diagonal[A](x: A) { related[A, A](x, x) }
proof diagonal {
    use swap[A, A](x, x)
    close
}
spec mixed(n: Int, b: Bool) { related[Bool, Int](b, n) and related[Int, Int](n, n) }
proof mixed {
    use swap[Int, Bool](n, b)
    use diagonal[Int](n)
    close
}";

#[test]
fn substitutions_can_swap_and_identify_parameters() {
    let reports = accepted(PAIRS);
    let mixed = reports
        .iter()
        .find(|report| report.name == "mixed")
        .unwrap();
    assert_eq!(mixed.axioms, ["base"]);
    rejected(&PAIRS.replace("use base[B, A](y, x)", "use base[A, B](y, x)"));
    open(&PAIRS.replace("    use diagonal[Int](n)\n", ""));
}

#[test]
fn specialization_preserves_a_premise_and_instantiates_quantified_sorts() {
    let source = "predicate ready[A](A)
predicate done[A](A)
spec advance[A](x: A) {
    prepared: ready[A](x)
    show done[A](x)
}
postulate advance
spec someReady[A] { exists x: A. ready[A](x) }
postulate someReady
spec next[B](y: B) {
    h: ready[B](y)
    show done[B](y)
}
proof next {
    use advance[B](y)
    close
}
spec counterexample[B] {
    impossible: forall v: B. ready[B](v) implies false
    show false
}
proof counterexample {
    use someReady[B] with chosen
    use impossible(chosen)
    close
}";
    accepted(source);
    open(&source.replace("    h: ready[B](y)\n", ""));
    rejected(&source.replace("use someReady[B]", "use someReady[Int]"));
}

#[test]
fn a_generic_conditional_specializes_to_the_boolean_case_expansion() {
    let source = "predicate mark[A](A)
spec marked[A](g: Bool, x: A, y: A) { mark[A](if g then x else y) }
postulate marked
spec boolean(g: Bool, x: Bool, y: Bool) {
    show mark[Bool]((g and x) or (not g and y))
}
proof boolean {
    use marked[Bool](g, x, y)
    close
}";
    accepted(source);
    open(&source.replace("not g and y", "g and y"));
}

#[test]
fn checking_a_boolean_instance_does_not_prove_the_scheme() {
    let source = "spec atMostTwo[A](x: A, y: A, z: A) { x = y or x = z or y = z }
proof atMostTwo { close }";
    accepted(
        &source
            .replace("atMostTwo[A]", "atMostTwo")
            .replace(": A", ": Bool"),
    );
    open(source);
}

#[test]
fn rejects_missing_unknown_duplicate_and_ill_sorted_actuals() {
    for (from, to) in [
        ("constant seed[A]", "constant seed[A, A]"),
        ("constant seed[A]: A", "constant seed[A]: Unknown"),
        ("function f[A, B](A) -> B", "function f[A, B](A) -> Unknown"),
        ("spec id[A](x: A)", "spec id[A, A](x: A)"),
        ("f[Int, Int](n) = n", "f(n) = n"),
        ("f[Int, Int](n) = n", "f[Int](n) = n"),
        ("f[Int, Int](n) = n", "f[Int, Int, Int](n) = n"),
        ("f[Int, Int](n) = n", "f[Bool, Int](n) = n"),
        ("f[Int, Int](n) = n", "f[Int, Bool](n) = n"),
        ("f[Int, Int](n) = n", "f[A, A](n) = n"),
        ("use id[Int](n)", "use id[Int, Int](n)"),
        ("use id[Int](n)", "use id[Bool](n)"),
        ("use id[Int](n)", "use id(n)"),
        ("use id[Int](n)", "use id[A](n)"),
    ] {
        assert!(EXAMPLE.contains(from));
        rejected(&EXAMPLE.replace(from, to));
    }
}

#[test]
fn recursive_uses_preserve_the_fixed_sort_tuple_even_if_term_arguments_fit() {
    let source = "spec descend[A, B](n: Int, x: A, y: B) {
    floor: 0 <= n
    show true
}
proof descend {
    decreases n
    arith smaller: n - 1 < n by norm
    close 0 <= n and n - 1 < n
    use descend[A, B](n - 1, x, y)
    close
}";
    accepted(source);
    let call = "use descend[A, B](n - 1, x, y)";
    for changed_call in [
        "use descend[B, A](n - 1, y, x)",
        "use descend[Int, B](n - 1, 0, y)",
    ] {
        let changed = source.replace(call, changed_call);
        let doc = parse(&changed).expect("the tuple is syntactically valid");
        assert!(check(&doc.decls, None).is_err(), "{changed}");
    }
}

#[test]
#[ignore = "requires a matched discovery build from build-discovery.sh"]
fn a_native_query_preserves_the_ground_rank_and_does_not_authorize_a_proof() {
    use std::io::Write;
    use std::path::Path;
    use std::process::{Command, Stdio};

    let source = EXAMPLE.replace("    use id[Int](n)\n", "");
    open(&source);
    let binary = Path::new(env!("CARGO_BIN_EXE_caffeine"))
        .parent()
        .unwrap()
        .with_file_name("discovery")
        .join("caffeine");
    let mut child = Command::new(binary)
        .args(["inspect", "-", "integer", "--stage", "json"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("run bash build-discovery.sh before the matched-build test");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(source.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let reply: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(reply["checked"], false, "{reply}");
    let cases = reply["cases"].as_array().unwrap();
    let ground = cases
        .iter()
        .find(|case| case["theorem"] == "integer")
        .unwrap();
    assert_eq!(ground["solver_result"]["answer"], "unsat", "{reply}");
    if let Some(proposed) = reply["proposal"].as_str() {
        accepted(proposed);
    }
    accepted(EXAMPLE);
}
