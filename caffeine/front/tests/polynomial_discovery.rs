//! R-ARITH-05. Candidates come from the proof's visible working and are
//! replayed independently on the proposed source.
#![forbid(unsafe_code)]

use caffeine_discovery::Observation;
use caffeine_front::{parser::parse, service::suggest_source};
use caffeine_kernel::{
    Report, check,
    syntax::{ArithmeticRule as Rule, ArithmeticStep, DeclKind, ProofKind, ProofLine},
};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

const GAP: &str = "\
spec squareGap(x: Int, y: Int) { x*x + y*y >= 2*x*y }
proof squareGap {
    close
}
";

const TWO_SQUARES: &str = "\
spec twoSquares(x: Int, y: Int) { x*x + y*y >= 0 }
proof twoSquares {
    close
}
";

const SCALE: &str = "\
spec squareStep(x: Int, y: Int) {
    step: x = y + 1
    show x*x = y*y + 2*y + 1
}
proof squareStep {
    close
}
";

const DEFINITION: &str = "\
function double(Int) -> Int
spec double_eq(x: Int) { double(x) = x + x }
defined double by double_eq
spec squared(x: Int) { double(x)*double(x) = 4*x*x }
proof squared {
    use double(x)
    close
}
";

const VOLUME: &str = "\
spec volume(x: Int, y: Int, z: Int) {
    hx: x >= 1
    hy: y >= 1
    hz: z >= 1
    show x*y*z >= 1
}
proof volume {
    close
}
";

fn discover(source: &str) -> Value {
    let text = suggest_source(source, |_| {
        Ok(Observation {
            output: "unknown\n".into(),
            assertions: vec!["[]".into(); 3],
            ..Observation::default()
        })
    });
    let reply: Value = serde_json::from_str(&text).unwrap();
    assert_eq!(reply["status"], "open", "{reply}");
    assert_eq!(reply["checked"], false);
    assert_eq!(reply["solver_failed"], false);
    let [case] = reply["cases"].as_array().unwrap().as_slice() else {
        panic!("expected one proof goal: {reply}");
    };
    assert!(case["events"].as_array().is_some_and(Vec::is_empty));
    reply
}

struct Proposal {
    source: String,
    steps: Vec<ArithmeticStep>,
    report: Report,
}

#[track_caller]
fn replayed_proposal(source: &str, theorem: &str) -> Proposal {
    let reply = discover(source);
    let edited = reply["proposal"]
        .as_str()
        .unwrap_or_else(|| panic!("expected polynomial working for {theorem}"));
    assert_eq!(reply["cases"][0]["arithmetic_origin"]["kind"], "source");
    let document = parse(edited).unwrap();
    let report = check(&document.decls, Some(theorem))
        .unwrap_or_else(|error| panic!("proposal failed independent replay: {error:?}\n{edited}"))
        .into_iter()
        .find(|report| report.name == theorem)
        .unwrap();
    assert!(report.axioms.is_empty());
    let statement = document
        .decls
        .into_iter()
        .find(|d| d.name == theorem)
        .unwrap();
    let DeclKind::Theorem { proof, .. } = statement.kind else {
        panic!("expected a theorem")
    };
    let ProofKind::Close {
        lines,
        complete: true,
    } = proof.kind
    else {
        panic!("expected a complete direct proof")
    };
    let steps = lines
        .into_iter()
        .filter_map(|line| match line {
            ProofLine::Arithmetic(step) => Some(step),
            _ => None,
        })
        .collect();
    Proposal {
        source: edited.into(),
        steps,
        report,
    }
}

#[test]
fn a_mixed_term_suggests_a_checked_square() {
    let proof = replayed_proposal(GAP, "squareGap");
    assert!(
        proof
            .steps
            .iter()
            .any(|step| matches!(step.rule, Rule::Square(_)))
    );
}

#[test]
fn nonnegative_squares_can_be_combined() {
    let proof = replayed_proposal(TWO_SQUARES, "twoSquares");
    let squares = proof
        .steps
        .iter()
        .filter(|step| matches!(step.rule, Rule::Square(_)));
    assert!(squares.count() >= 2);
    assert!(
        proof
            .steps
            .iter()
            .any(|step| matches!(step.rule, Rule::Lin(_)))
    );
}

#[test]
fn an_integral_quotient_scales_a_named_equality() {
    let proof = replayed_proposal(SCALE, "squareStep");
    assert!(
        proof
            .steps
            .iter()
            .any(|step| matches!(&step.rule, Rule::Scale(source, _) if source == "step"))
    );
}

#[test]
fn scale_references_the_written_definition_use() {
    let proof = replayed_proposal(DEFINITION, "squared");
    assert!(
        proof
            .steps
            .iter()
            .any(|step| matches!(&step.rule, Rule::Scale(source, _) if source == "@1"))
    );
    assert_eq!(proof.report.direct, ["double_eq"]);
    assert!(proof.source.contains("    use double(x)\n"));
    let without_use = proof.source.replace("    use double(x)\n", "");
    assert!(check(&parse(&without_use).unwrap().decls, Some("squared")).is_err());
}

fn references(rule: &Rule) -> Vec<&str> {
    match rule {
        Rule::Lin(weights) => weights.iter().map(|(_, source)| source.as_str()).collect(),
        Rule::Product(a, b) | Rule::Antisymm(a, b) | Rule::FloorUnique(a, b) => vec![a, b],
        Rule::Round(source, _) | Rule::Scale(source, _) => vec![source],
        Rule::Division(step) => step.guard.as_deref().into_iter().collect(),
        Rule::Cast(source) | Rule::Tighten(source) | Rule::IntegralFrom(source) => vec![source],
        Rule::Split(step) => step
            .left
            .iter()
            .chain(&step.right)
            .filter(|(_, source)| source != "@guard")
            .map(|(_, source)| source.as_str())
            .collect(),
        Rule::Integral => vec![],
        Rule::Norm | Rule::Word | Rule::Square(_) | Rule::FloorBounds => vec![],
    }
}

#[test]
fn a_cubic_bound_replays_with_the_dependencies_of_a_second_product() {
    let proof = replayed_proposal(VOLUME, "volume");
    let labels: BTreeSet<_> = proof.steps.iter().map(|step| step.name.as_str()).collect();
    let mut product_ancestry = BTreeMap::new();
    let mut layered = false;
    for step in &proof.steps {
        let product = matches!(step.rule, Rule::Product(..));
        let mut has_earlier_product = false;
        for source in references(&step.rule) {
            if labels.contains(source) {
                let earlier = product_ancestry
                    .get(source)
                    .expect("a referenced row must precede its use");
                has_earlier_product |= *earlier;
            }
        }
        if product {
            assert!(!step.references_goal());
            layered |= has_earlier_product;
        }
        assert!(
            product_ancestry
                .insert(step.name.as_str(), product || has_earlier_product)
                .is_none()
        );
    }
    assert!(
        layered,
        "expected a product that depends on an earlier product\n{}",
        proof.source
    );
}

#[test]
fn insufficient_premises_produce_no_polynomial_edit() {
    for (label, source) in [
        (
            "stronger mixed-term bound",
            GAP.replace("2*x*y }", "2*x*y + 1 }"),
        ),
        (
            "opposite shift",
            SCALE.replace("step: x = y + 1", "step: x = y - 1"),
        ),
        (
            "missing lower bound",
            VOLUME.replace("    hz: z >= 1\n", ""),
        ),
        ("missing use", DEFINITION.replace("    use double(x)\n", "")),
    ] {
        let reply = discover(&source);
        assert!(reply["proposal"].is_null(), "{label}: {reply}");
        assert!(
            reply["cases"][0]["arithmetic_origin"].is_null(),
            "{label}: {reply}"
        );
    }
}

#[test]
fn an_offered_definition_is_not_an_established_scale_premise() {
    let source = DEFINITION.replace("    use double(x)", "    allow double_eq");
    let reply = discover(&source);
    let case = &reply["cases"][0];
    assert!(
        case["smt"].as_str().unwrap().contains(":qid double_eq"),
        "{case}"
    );
    assert!(reply["proposal"].is_null(), "{reply}");
    assert!(case["arithmetic_origin"].is_null(), "{case}");
}
