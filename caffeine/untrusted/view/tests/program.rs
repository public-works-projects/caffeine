//! What the program itself prints, and how it ends.
use std::{fs, path::PathBuf, process::Command};

const GOOD: &str = "predicate P predicate Q postulate spec h { P }
spec good { P }
proof good {
    P by h
    done
}
";

fn ask(args: &[&str]) -> (Option<i32>, String, String) {
    let program = Command::new(env!("CARGO_BIN_EXE_caffeine"))
        .args(args)
        .output()
        .unwrap();
    let text = |bytes| String::from_utf8(bytes).unwrap();
    (
        program.status.code(),
        text(program.stdout),
        text(program.stderr),
    )
}

// Each test has a file of its own, since they run side by side.
fn file(name: &str, text: &str) -> String {
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    fs::write(&path, text).unwrap();
    path.to_str().unwrap().to_owned()
}

#[test]
fn a_checked_proof_names_what_it_assumes() {
    let whole = ask(&[&file("whole.caf", GOOD)]);
    assert_eq!(whole.0, Some(0));
    assert!(
        whole.1.contains("Checked good  P\n  Assumes h\n"),
        "{whole:?}"
    );
    let open = format!("{GOOD}spec open {{ Q }} proof open {{ done }}");
    let part = ask(&[&file("part.caf", &open)]);
    assert_eq!(part.0, Some(1));
    assert!(part.2.contains("good: checked\n  Assumes h\n"), "{part:?}");
}

#[test]
fn a_definition_stands_beside_an_open_proof() {
    let define = "function f(N) -> N data N { Z, S(prev: N) }
def spec f(n: N) { match n { Z { } S(k) { f(n) = k } } }
";
    let said = "Defined f by f\n  Nothing is said about `f(Z)`\n";
    let whole = ask(&[&file("defined.caf", define)]);
    assert_eq!((whole.0, &*whole.1), (Some(0), said));
    let open = format!("{define}spec open {{ f(Z) = Z }} proof open {{ done }}");
    let part = ask(&[&file("defined-part.caf", &open)]);
    assert_eq!(part.0, Some(1));
    assert!(part.2.contains(said), "{part:?}");
}

#[test]
fn an_unreadable_file_is_no_failed_proof() {
    for before in [&[][..], &["--record"], &["--cursor", "0"]] {
        let args = [before, &["/no/such/file.caf"]].concat();
        assert_eq!(ask(&args).0, Some(2), "{args:?}");
    }
    let open = file("record.caf", "predicate P spec s { P } proof s { done }");
    assert_eq!(ask(&["--record", &open]).0, Some(1));
}

#[test]
fn help_is_no_file() {
    let (code, out, _) = ask(&["--help"]);
    assert_eq!(code, Some(0));
    for word in ["--cursor", "--record", "cannot be read"] {
        assert!(out.contains(word), "{word}");
    }
    assert_eq!(ask(&[]).0, Some(2));
}

#[test]
fn a_byte_order_mark_says_nothing() {
    let marked = ask(&[&file("mark.caf", &format!("\u{feff}{GOOD}"))]);
    assert_eq!(marked.0, Some(0), "{marked:?}");
    // It counts as a byte, and not as a column.
    let wrong = file("mark-wrong.caf", "\u{feff}wrong");
    assert!(ask(&[&wrong]).2.contains("mark-wrong.caf:1:1:"));
    let reply = ask(&["--cursor", "0", &wrong]).1;
    assert!(reply.contains("\"start\":3"), "{reply}");
    let inside = GOOD.replacen("spec", "\u{feff}spec", 1);
    assert_eq!(ask(&[&file("mark-inside.caf", &inside)]).0, Some(1));
}
