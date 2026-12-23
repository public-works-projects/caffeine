#![forbid(unsafe_code)]

use caffeine_front::{
    parser::{insert, parse},
    service::{check_source, definedness_source, suggest_source},
};
use serde_json::{Value, json};

fn reply(source: &str) -> Value {
    serde_json::from_str(&check_source(source)).unwrap()
}

#[test]
fn the_same_schema_and_trigger_reach_the_kernel() {
    let statement = "spec step[A](x: A) {
    h: P[A](x)
    show P[A](f[A](x))
    trigger P[A](x)
}";
    let declarations = "predicate P[A](A)\nfunction f[A](A) -> A";
    let inline = parse(&format!("{declarations}\npostulate {statement}")).unwrap();
    let separate = parse(&format!("{declarations}\n{statement}\npostulate step")).unwrap();
    assert_eq!(inline.spec_names, ["step"]);
    assert_eq!(inline.spec_names, separate.spec_names);
    assert_eq!(inline.triggers, separate.triggers);
    assert_eq!(inline.trigger_binders, separate.trigger_binders);
    let a = inline.decls.last().unwrap();
    let b = separate.decls.last().unwrap();
    assert_eq!(a.sort_params, b.sort_params);
    assert_eq!(a.kind, b.kind);
    assert!(inline.inline_postulates.contains("step"));
    assert!(separate.inline_postulates.is_empty());
}

#[test]
fn spelling_does_not_change_direct_or_transitive_dependencies() {
    let source = "predicate P()
predicate Q()
postulate spec seed { P() }
spec link { P() implies Q() }
postulate link
spec pending { true }
todo pending
spec middle { Q() }
proof middle {
    use seed
    use link
    close
}
spec last { Q() }
proof last {
    use middle
    close
}";
    let checked = reply(source);
    assert_eq!(checked["checked"], true, "{checked}");
    let session: Value =
        serde_json::from_str(&suggest_source(source, |_| panic!("unexpected solver"))).unwrap();
    for result in [&checked, &session] {
        assert_eq!(result["postulates"], json!(["link", "seed"]));
        assert_eq!(result["todo"], json!(["pending"]));
        assert_eq!(
            result["postulate_forms"],
            json!({"link":"separate","seed":"inline"})
        );
        assert_eq!(
            result["assumptions"]["last"]["postulates"],
            result["postulates"]
        );
    }
    let long = source.replace(
        "postulate spec seed { P() }",
        "spec seed { P() }\npostulate seed",
    );
    let separate = reply(&long);
    assert_eq!(separate["postulate_forms"]["seed"], "separate");
    assert_eq!(separate["specs"], checked["specs"]);
    assert_eq!(separate["assumptions"], checked["assumptions"]);
}

#[test]
fn only_a_named_postulate_can_use_the_short_form() {
    for source in [
        "todo spec law { true }",
        "proof spec law { true }",
        "postulate spec { show false }",
        "postulate\nspec law { true }",
        "postulate law { true }",
        "postulate spec law { true }\nspec law { true }",
    ] {
        assert!(parse(source).is_err(), "{source}");
    }
    for other in ["proof law { close }", "postulate law", "todo law"] {
        for source in [
            format!("postulate spec law {{ true }}\n{other}"),
            format!("{other}\npostulate spec law {{ true }}"),
        ] {
            let err = parse(&source).unwrap_err();
            assert!(
                err.message.contains("already has a justification"),
                "{err:?}"
            );
        }
    }
}

#[test]
fn editing_a_proof_leaves_both_authored_spellings_in_place() {
    let prefix = "// λ\r\npostulate // rule\r\n    spec base { true }\r\nspec external { true }\r\npostulate external\r\n";
    let src = format!("{prefix}spec demo {{ true }}\r\nproof demo {{\r\n    close\r\n}}");
    let doc = parse(&src).unwrap();
    let edited = insert(&src, &doc.slots[0], &["use base".into()]);
    assert!(edited.starts_with(prefix));
    assert!(edited.contains("use base\r\n"));
    let checked = reply(&edited);
    assert_eq!(checked["checked"], true, "{checked}");
    assert_eq!(checked["specs"][0]["postulates"], json!(["base"]));
}

#[test]
fn optional_statement_advice_still_sees_inline_postulates() {
    let source = "postulate spec law(x: Int) { divTrunc(x, 0) = 0 }";
    let advice: Value = serde_json::from_str(&definedness_source(source)).unwrap();
    assert_eq!(advice["findings"][0]["name"], "law", "{advice}");
    assert_eq!(advice["findings"][0]["status"], "warning");
}
