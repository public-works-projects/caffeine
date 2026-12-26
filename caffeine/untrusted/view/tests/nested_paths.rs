//! Blocks inside a branch that supposes several paths again. What stands on
//! one of those paths can be named there, and the paths do not multiply.
#![forbid(unsafe_code)]
use caffeine_view::check_source;
use serde_json::Value;

fn run(source: &str) -> Value {
    serde_json::from_str(&check_source(source, source.len())).unwrap()
}

const HEAD: &str = "predicate A predicate B predicate C predicate D predicate E
predicate X predicate Y predicate Z
postulate spec xy { X implies Y }
postulate spec yz { Y implies Z }
postulate spec ed { E implies D }
spec t { (A implies A) and (C implies C) }
proof t {
assume A
assume C
if B {
X implies Y by xy
assume X
Y by X
Y implies Z by yz
";

#[test]
fn unrestrict_reaches_the_path_around_the_block() {
    let reply = run(include_str!("nested/unrestrict.caf"));
    assert_eq!(reply["checked"], true, "{}", reply["error"]);
    for body in [
        "if D { unrestrict Y }",
        "if D { if E { unrestrict Y } }",
        "if D { unrestrict Y\nif E { unrestrict Y } }",
        "if D { if E { if A { unrestrict Y } }\nunrestrict Y }\nZ by Y",
        "if D { Z by Y\nunrestrict Z }\nZ by Z",
        "if D { if E { Z by Y\nunrestrict Z } }\nZ by Z",
        "if D { E implies D by ed\nassume E\nZ by Y\nunrestrict Z }\nZ by Z",
    ] {
        let reply = run(&format!("{HEAD}{body}\n}}\nclose }}"));
        assert_eq!(reply["checked"], true, "{body}: {}", reply["error"]);
    }
    // What needs the branch stays in it.
    for body in ["if Y { Z by Y }", "if Z { unrestrict Z }"] {
        let body = body.replace("if Y", "if D");
        let source = format!("{HEAD}{body}\n}}\nclose }}").replace("Y implies Z by yz\n", "");
        let reply = run(&source);
        assert_eq!(reply["status"], "open", "{body}");
    }
}

#[test]
fn nested_branches_do_not_multiply_the_paths() {
    for source in [
        include_str!("nested/depth.caf"),
        include_str!("nested/step.caf"),
    ] {
        let reply = run(source);
        assert_eq!(reply["checked"], true, "{}", reply["error"]);
    }
}
