#![forbid(unsafe_code)]

use std::io::Write;
use std::process::{Command, Output, Stdio};

const ADJUNCTION: &str = include_str!("../../examples/adjunction.open.caf");
const AGREEMENT: &str = include_str!("../../examples/evalAgree.open.caf");

fn run(args: &[&str], source: Option<&str>) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_caffeine"))
        .args(args)
        .env_clear()
        .env("PATH", "")
        .stdin(if source.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("launch caffeine");
    if let Some(source) = source {
        child
            .stdin
            .take()
            .expect("capture stdin")
            .write_all(source.as_bytes())
            .expect("write source");
    }
    child.wait_with_output().expect("wait for caffeine")
}

#[test]
fn empty_and_invalid_invocations_report_usage_on_stderr() {
    let empty = run(&[], None);
    assert_eq!(empty.status.code(), Some(2));
    assert!(empty.stdout.is_empty());
    let help = run(&["--help"], None);
    assert!(help.status.success());
    assert_eq!(empty.stderr, help.stdout);
    let usage = String::from_utf8(help.stdout.clone()).expect("UTF-8 help");
    assert!(usage.contains("caffeine check [--independent] FILE [SPEC]"));
    assert!(!usage.contains("caffeine studio"));
    for args in [
        &["check", "-", "--independent"][..],
        &["inspect", "-", "--stage", "unrecognized"],
        &["inspect", "--rlimit", "5", "-"],
        &["inspect", "-", "--stage", "core", "--stage", "smt"],
        &["prove", "-", "--rlimit", "0"],
        &["explain-trust", "-"],
    ] {
        let output = run(args, None);
        assert_eq!(output.status.code(), Some(2), "{args:?}");
        assert!(output.stdout.is_empty());
        assert!(output.stderr.starts_with(b"invalid arguments\n\n"));
        assert!(output.stderr.ends_with(&help.stdout));
    }
}

#[test]
fn the_retired_studio_command_points_to_the_desktop_application() {
    let absent = "/dev/null/caffeine-test.caf";
    for args in [&["studio"][..], &["studio", absent]] {
        let output = run(args, None);
        assert_eq!(output.status.code(), Some(2));
        assert!(output.stdout.is_empty());
        let diagnostic = String::from_utf8(output.stderr).expect("UTF-8 migration diagnostic");
        assert!(diagnostic.contains("embedded `caffeine studio` command has been retired"));
        assert!(diagnostic.contains("standalone Caffeine Studio desktop application"));
        assert!(!diagnostic.contains(absent));
    }
}

#[test]
fn selected_proof_leaves_later_open_untouched() {
    let source = r#"
sort A
spec earlier(a: A) { show a = a }
proof earlier { close }
spec later(a: A) { show a = a }
proof later {}
"#;
    let output = run(&["prove", "-", "earlier"], Some(source));
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, source.as_bytes());
}

#[test]
fn offline_inspection_stops_at_an_open_prefix() {
    let output = run(&["inspect", "-", "--stage", "core"], Some(ADJUNCTION));
    assert!(output.status.success(), "{output:?}");
    let report = String::from_utf8(output.stdout).expect("UTF-8 report");
    assert!(report.contains("unit / Direct"), "{report}");
    assert!(report.contains("Later queries pending"), "{report}");
    assert!(!report.contains("alphaMonotone"), "{report}");

    let selected = run(
        &["inspect", "--stage", "core", "-", "alphaMonotone"],
        Some(ADJUNCTION),
    );
    assert_eq!(selected.status.code(), Some(1), "{selected:?}");
    assert!(selected.stdout.is_empty());
    assert!(
        String::from_utf8_lossy(&selected.stderr).contains("Cannot reach spec"),
        "{selected:?}"
    );
}

#[test]
fn check_distinguishes_a_missing_spec_from_a_postulate() {
    let source = "spec pending { show true }\npostulate pending\n";
    for (name, expected) in [
        ("absent", "unknown spec 'absent'"),
        ("pending", "'pending' has no checked spec proof"),
    ] {
        let output = run(&["check", "-", name], Some(source));
        assert_eq!(output.status.code(), Some(1));
        assert!(output.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(expected),
            "{output:?}"
        );
    }
}

#[test]
fn smt_inspection_resets_between_induction_cases() {
    let output = run(&["inspect", "-", "--stage", "smt"], Some(AGREEMENT));
    assert!(output.status.success(), "{output:?}");
    let script = String::from_utf8(output.stdout).expect("UTF-8 SMT-LIB query");
    for case in ["VarRef", "Numeral", "Binary"] {
        assert!(
            script.contains(&format!("; evalAgree / {case}\n")),
            "{script}"
        );
    }
    assert_eq!(script.matches("(reset)\n").count(), 3, "{script}");
}
