use super::*;
use crate::parser::parse;
use caffeine_kernel::close_cases;
use serde_json::json;

#[test]
fn only_native_binary_integer_division_has_euclidean_meaning() {
    let doc = parse(
        "function div(Int, Int) -> Int\nfunction mod(Int, Int) -> Int\n\
         spec demo(n: Int) { true }\nproof demo { close }",
    )
    .unwrap();
    let goal = close_cases(&doc.decls, "demo").unwrap().remove(0).goal;
    let x = json!(["app", "n", 49167, "Int", []]);
    let d = json!(["app", "-5", 512, "Int", []]);
    let bin = |name: &str, kind: u64| json!(["app", name, kind, "Int", [x, d]]);
    let head = |node: &Value| {
        let Expr::App(name, _) = read(&goal, node, 16)? else {
            return None;
        };
        Some(name)
    };
    for (op, kind, swapped) in [("div", 523, 525), ("mod", 525, 523)] {
        assert_eq!(head(&bin(op, kind)), Some(format!("$int.{op}")));
        let alias = format!("$caffeine.user.{op}");
        assert_eq!(head(&bin(&alias, 49167)), Some(op.into()));
        for wrong in [522, 524, 49167, swapped] {
            assert!(head(&bin(op, wrong)).is_none());
        }
        for node in [
            bin(&alias, kind),
            json!(["app", op, kind, "Real", [x, d]]),
            json!(["app", op, kind, {"datatype":"Int"}, [x, d]]),
            json!(["app", op, kind, "Int", [x]]),
            json!(["app", op, kind, "Int", [x, d, x]]),
            json!(["app", op, kind, "Int", [x, ["app", "0", 512, "Real", []]]]),
        ] {
            assert!(head(&node).is_none(), "{node}");
        }
    }
}

mod real_ranks;
