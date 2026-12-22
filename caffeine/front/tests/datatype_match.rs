use caffeine_front::{parser::parse, service::check_source};
use serde_json::Value;

fn check(source: &str) -> Value {
    serde_json::from_str(&check_source(source)).unwrap()
}

#[test]
fn old_split_points_to_the_keyword_even_after_a_measure_and_allows() {
    let source = include_str!("../../examples/swap.caf");
    let old = source.replace("match n", "cases n");
    let error = parse(&old).unwrap_err();
    let line = old.lines().nth(error.pos.line - 1).unwrap();
    assert_eq!(&line[error.pos.column - 1..], "cases n {");
    assert!(error.message.contains("Replace `cases n` with `match n`"));
}

#[test]
fn statement_arms_do_not_get_the_datatype_migration() {
    let error = parse("spec p { true }\nproof p { cases { _ { close } } }").unwrap_err();
    assert!(error.message.contains("at least one guard"), "{error:?}");
    assert!(!error.message.contains("match"));
}

#[test]
fn match_does_not_assume_the_property_for_a_child() {
    let src = "data N = Z | S(N)
predicate P(N)
spec first { P(Z) }
postulate first
spec step(k: N) { P(k) implies P(S(k)) }
postulate step
spec all(n: N) { P(n) }
proof all {
    match n {
        Z {
            use first
            close
        }
        S(k) {
            use step(k)
            close
        }
    }
}";
    let split = check(src);
    assert_eq!(split["status"], "open", "{split}");
    let induction = check(&src.replace("match n", "induction n"));
    assert_eq!(induction["checked"], true, "{induction}");
}

#[test]
fn match_requires_all_constructors() {
    let reply =
        check("data N = Z | S(N)\nspec f(n: N) { n = n }\nproof f { match n { Z { close } } }");
    assert!(
        reply["summary"]
            .as_str()
            .unwrap()
            .contains("missing case 'S' in match on n"),
        "{reply}"
    );
}
