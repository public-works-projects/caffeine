#![forbid(unsafe_code)]

use std::fs;
use std::io::ErrorKind;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

const ADJUNCTION: &str = include_str!("../../examples/adjunction.caf");
const AGREEMENT: &str = include_str!("../../examples/agreement.caf");

struct TestDirectory(PathBuf);

impl TestDirectory {
    fn new() -> Self {
        static NEXT_ID: AtomicU64 = AtomicU64::new(0);
        loop {
            let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
            let path =
                std::env::temp_dir().join(format!("caffeine-test-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("could not create {}: {error}", path.display()),
            }
        }
    }
}

impl Drop for TestDirectory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run(source: &str, action: &str, theorem: Option<&str>) -> Output {
    let dir = TestDirectory::new();
    fs::write(dir.0.join("proof.caf"), source).expect("write test input");
    let mut command = Command::new(env!("CARGO_BIN_EXE_caffeine"));
    command
        .current_dir(&dir.0)
        .env_clear()
        .env("PATH", "")
        .arg(action);
    if action == "check" {
        command.arg("--independent");
    }
    command.arg("proof.caf").args(theorem);
    command.output().expect("run caffeine")
}

fn accepted(source: &str, action: &str, theorem: Option<&str>) -> String {
    let output = run(source, action, theorem);
    assert!(
        output.status.success(),
        "{action} {theorem:?} failed with {}\nstdout:\n{}\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("UTF-8 CLI output")
}

fn rejected(source: &str, theorem: Option<&str>) -> String {
    let output = run(source, "check", theorem);
    assert_eq!(
        output.status.code(),
        Some(1),
        "expected a proof diagnostic for {theorem:?}\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stderr).expect("UTF-8 diagnostics")
}

fn has(output: &str, expected: &str) {
    assert!(
        output.contains(expected),
        "missing {expected:?} in:\n{output}"
    );
}

fn lacks(output: &str, unexpected: &str) {
    assert!(
        !output.contains(unexpected),
        "unexpected {unexpected:?} in:\n{output}"
    );
}

fn replace_once(source: &str, original: &str, replacement: &str) -> String {
    assert_eq!(
        source.matches(original).count(),
        1,
        "fixture must contain exactly one {original:?}"
    );
    source.replacen(original, replacement, 1)
}

#[test]
fn check_both_ppa_fragments_without_a_solver() {
    accepted(ADJUNCTION, "check", None);
    accepted(AGREEMENT, "check", Some("evalAgree"));
}

#[test]
fn adjunction_proofs_report_actual_axiom_dependencies() {
    let unit = accepted(ADJUNCTION, "explain-trust", Some("unit"));
    has(&unit, "unit");
    has(&unit, "direct premises: reflM, toRight\n");
    has(&unit, "axioms (transitive): reflM, toRight\n");
    lacks(&unit, "toLeft");
    lacks(&unit, "transL");

    let monotonicity = accepted(ADJUNCTION, "explain-trust", Some("alphaMonotone"));
    has(&monotonicity, "alphaMonotone");
    has(&monotonicity, "direct premises: toLeft, transL, unit\n");
    has(
        &monotonicity,
        "axioms (transitive): reflM, toLeft, toRight, transL\n",
    );
}

#[test]
fn removing_one_direction_only_breaks_monotonicity() {
    let (start, rest) = ADJUNCTION.split_once("axiom toLeft").expect("toLeft axiom");
    let (_, end) = rest.split_once('}').expect("end of toLeft axiom");
    let without_to_left = format!("{start}{end}");

    accepted(&without_to_left, "check", Some("unit"));
    has(&rejected(&without_to_left, Some("alphaMonotone")), "toLeft");
    accepted(ADJUNCTION, "check", Some("alphaMonotone"));
}

#[test]
fn inspect_shows_the_statement_and_induction_context() {
    let output = accepted(AGREEMENT, "inspect", Some("evalAgree"));
    for expected in [
        "evalAgree",
        "induction property",
        "agree(e, s, t)",
        "eval(e, s) = eval(e, t)",
        "case VarRef",
        "case Numeral",
        "case Binary",
        "left for child a : (agree(a, s, t) implies (eval(a, s) = eval(a, t)))",
        "right for child b : (agree(b, s, t) implies (eval(b, s) = eval(b, t)))",
        "axioms (transitive): none",
    ] {
        has(&output, expected);
    }
}

#[test]
fn induction_needs_every_constructor() {
    let source = replace_once(AGREEMENT, "Numeral(n) => refl", "");
    let diagnostic = rejected(&source, Some("evalAgree"));
    has(&diagnostic, "missing");
    has(&diagnostic, "Numeral");
}

#[test]
fn parent_agreement_cannot_be_passed_as_child_agreement() {
    let source = replace_once(AGREEMENT, "left(fun x hx => h(x)(orLeft(hx)))", "left(h)");
    let diagnostic = rejected(&source, Some("evalAgree"));
    has(&diagnostic, "expected");
    has(&diagnostic, "Binary");
    has(&diagnostic, "left for child a");
}

#[test]
fn induction_requires_generalizing_the_dependent_premise() {
    let source = replace_once(AGREEMENT, "induction e generalizing h", "induction e");
    let diagnostic = rejected(&source, Some("evalAgree"));
    has(&diagnostic, "premise 'h' depends on 'e'");
    has(&diagnostic, "generalizing");
}

#[test]
fn left_child_equality_cannot_replace_right_child_equality() {
    let source = replace_once(AGREEMENT, "(ha, hb)", "(ha, ha)");
    let diagnostic = rejected(&source, Some("evalAgree"));
    has(&diagnostic, "expected");
    has(&diagnostic, "eval(b,");
}

#[test]
fn induction_requires_a_datatype() {
    let source = r#"
sort AExp
function VarRef(AExp) -> AExp
function Numeral(AExp) -> AExp
function Binary(AExp, AExp) -> AExp

theorem noInduction(e: AExp) {
    show e = e
    proof {
        induction e {
            VarRef(v) with smaller => refl
            Numeral(n) with smaller => refl
            Binary(a,b) with left, right => refl
        }
    }
}
"#;
    let diagnostic = rejected(source, Some("noInduction"));
    has(&diagnostic, "AExp");
    has(&diagnostic, "datatype");
}

#[test]
fn introduction_requires_a_fresh_local() {
    let source = replace_once(
        AGREEMENT,
        "left(fun x hx => h(x)(orLeft(hx)))",
        "left(fun s hx => h(s)(orLeft(hx)))",
    );
    let diagnostic = rejected(&source, Some("evalAgree"));
    has(&diagnostic, "'s' is already in scope");
}

#[test]
fn term_instantiation_checks_the_declared_sort() {
    let source = replace_once(
        ADJUNCTION,
        "toRight(x, alpha(x))",
        "toRight(alpha(x), alpha(x))",
    );
    let diagnostic = rejected(&source, Some("unit"));
    has(&diagnostic, "sort");
    has(&diagnostic, "L");
    has(&diagnostic, "M");
}

#[test]
fn selected_theorem_does_not_hide_malformed_source() {
    let source = format!("{ADJUNCTION}\n@\n");
    let line = source.lines().count();
    let diagnostic = rejected(&source, Some("unit"));
    has(&diagnostic, &format!("proof.caf:{line}:1"));
}
