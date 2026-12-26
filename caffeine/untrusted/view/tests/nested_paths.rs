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

// Until a line needs one of the paths around it, a branch is on one path, and
// so is a block in it.
#[test]
fn an_assume_in_a_branch_keeps_its_blocks_on_one_path() {
    for (heads, body) in [
        (
            "AC",
            "if B { D implies E by de\nassume D\nX or Y by xory\ncases { X { E by D } Y { X implies Y by xy\nE by D } }\nE by D }",
        ),
        (
            "AC",
            "if B { D implies A by da\nassume D\nY or X by xory\ncases { X { Y by xy } Y { } }\nif E { Y by Y } }",
        ),
        (
            "DE",
            "if not Y { Y implies D by yd\nassume Y\nif not E { if X { }\nunrestrict X } }",
        ),
        (
            "DA",
            "if not C { if B { X implies Y by xy }\nassume B\ncases { not C { } C { if A { }\nA by A implies B } } }",
        ),
        (
            "YE",
            "if not D { D implies E by de\nassume D\nif Y { if not Y { }\nX by Y } }",
        ),
        (
            "YB",
            "cases { not X { } X { D implies E by de\nassume D\nif not X { if Y { if not Y { }\nX by not X implies D } } } }",
        ),
    ] {
        let mut source = String::new();
        for name in ["A", "B", "C", "D", "E", "X", "Y"] {
            source += &format!("predicate {name}\n");
        }
        for (name, says) in RULES {
            source += &format!("postulate spec {name} {{ {says} }}\n");
        }
        let goals: Vec<_> = heads
            .chars()
            .map(|h| format!("({h} implies {h})"))
            .collect();
        source += &format!("spec t {{ {} }}\nproof t {{\n", goals.join(" and "));
        for head in heads.chars() {
            source += &format!("assume {head}\n");
        }
        let reply = run(&(source + body + "\nclose }"));
        assert_eq!(reply["checked"], true, "{body}: {}", reply["error"]);
    }
}

const RULES: [(&str, &str); 6] = [
    ("da", "D implies A"),
    ("de", "D implies E"),
    ("dx", "not X implies D"),
    ("xory", "Y or X"),
    ("xy", "X implies Y"),
    ("yd", "Y implies D"),
];
