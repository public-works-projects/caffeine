#![forbid(unsafe_code)]

use caffeine_front::{parser::parse, service::check_source};
use caffeine_kernel::close_cases;
use serde_json::Value;

fn check(src: &str) -> Value {
    serde_json::from_str(&check_source(src)).unwrap()
}

const ORDERED: &str = "spec low(x: Int) { x >= 0 }
postulate low
spec example(x: Int, y: Int) { x+y >= 0 }
proof example {
    use low(x)
    arith first: x >= 0 by lin 1 @1
    use low(y)
    arith total: x+y >= 0 by lin 1 first, 1 @2
    close
}";

#[test]
fn only_earlier_applications_have_indices_and_effects_follow_source_order() {
    let reply = check(ORDERED);
    assert_eq!(reply["checked"], true, "{reply}");
    let doc = parse(ORDERED).unwrap();
    let cases = close_cases(&doc.decls, "example").unwrap();
    let effects = &cases[0].effects;
    assert_eq!(effects.len(), 4);
    for (effect, prefix) in
        effects
            .iter()
            .zip(["use low(x)", "arith first", "use low(y)", "arith total"])
    {
        assert!(effect.starts_with(prefix), "{effects:?}");
    }
    let early = check(&ORDERED.replace("x >= 0 by lin 1 @1", "y >= 0 by lin 1 @2"));
    assert!(
        early["summary"]
            .as_str()
            .unwrap()
            .contains("earlier ground fact"),
        "{early}"
    );
}

#[test]
fn witness_scope_starts_at_use_and_names_cannot_collide_with_prior_rows() {
    let src = "spec choose { exists z: Int. z >= 0 }
postulate choose
spec test { true }
proof test {
    arith first: 0 = 0 by norm
    use choose with x
    arith second: x = x by norm
    close
}";
    let reply = check(src);
    assert_eq!(reply["checked"], true, "{reply}");
    for invalid in [
        src.replace("0 = 0", "x = x"),
        src.replace("arith first:", "arith x:"),
        src.replace("arith second:", "arith x:"),
    ] {
        let reply = check(&invalid);
        assert_eq!(reply["status"], "input-error", "{reply}");
    }
}
