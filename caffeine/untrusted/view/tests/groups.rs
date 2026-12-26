//! Statements further down, and statements that are proved together.
#![forbid(unsafe_code)]
use caffeine_view::{check_source, record_source};
use serde_json::{Value, json};

const HEAD: &str = "data N { Z, S(prev: N) }
predicate P(N) predicate Q(N)
postulate spec z(n: N) { P(Z) and Q(Z) }
postulate spec pq(n: N) { Q(n) implies P(S(n)) }
postulate spec qp(n: N) { P(n) implies Q(S(n)) }
postulate spec bad { false }
spec allP(n: N) { P(n) }
spec allQ(n: N) { Q(n) }
";

const P: &str = "proof allP { decreases n
match n { Z { P(n) by z(n) } S(k) { Q(k) by allQ(k)
P(n) by pq(k) } }
done }
";
const Q: &str = "proof allQ { decreases n
match n { Z { Q(n) by z(n) } S(k) { P(k) by allP(k)
Q(n) by qp(k) } }
done }
";

fn run(src: &str) -> Value {
    serde_json::from_str(&check_source(src, src.len())).unwrap()
}

#[track_caller]
fn checks(src: &str) -> Value {
    let doc = run(src);
    assert_eq!(doc["checked"], true, "{src}\n{}", doc["error"]);
    doc
}

#[track_caller]
fn refused(src: &str, message: &str) -> Value {
    let doc = run(src);
    assert_ne!(doc["checked"], true, "{src}");
    let error = doc["error"]["message"].as_str().unwrap();
    assert!(error.contains(message), "{src}\n{error}");
    doc
}

fn assumes(doc: &Value, name: &str) -> Value {
    let specs = doc["specs"].as_array().unwrap();
    let spec = specs.iter().find(|spec| spec["name"] == name);
    spec.map_or(Value::Null, |spec| spec["postulates"].clone())
}

#[test]
fn a_statement_may_stand_further_down() {
    let a = "data N { Z } predicate A spec a { A } spec b { A } postulate spec p { A }\n";
    let doc = checks(&format!(
        "{a}proof a {{ A by b\ndone }} proof b {{ A by p\ndone }}"
    ));
    assert_eq!(assumes(&doc, "a"), json!(["p"]));
    let src = "data N { Z } predicate A spec a { A } proof a { A by b\ndone } spec b { A }";
    let doc = refused(src, "Nothing stands behind `b`");
    assert_eq!(doc["proofs"][0]["status"], "waiting");
    assert_eq!(doc["proofs"][0]["waits"], json!(["b"]));
    assert_eq!(doc["not_started"], json!(["b"]));
    let open = format!("{a}proof a {{ A by b\ndone }} proof b {{ done }}");
    let doc = refused(&open, "Still need A");
    assert_eq!(assumes(&doc, "a"), Value::Null);
    assert_eq!(doc["proofs"][0]["checked"], false);
    assert_eq!(doc["proofs"][0]["waits"], json!(["b"]));
    let circle = format!("{a}proof a {{ A by b\ndone }} proof b {{ A by a\ndone }}");
    refused(
        &circle,
        "`a` and `b` use each other: a uses b (line 2), b uses a (line 3)",
    );
    assert!(record_source(&open).is_err());
}

#[test]
fn a_group_is_proved_together() {
    for src in [format!("{HEAD}{P}{Q}"), format!("{HEAD}{Q}{P}")] {
        let doc = checks(&src);
        for name in ["allP", "allQ"] {
            assert_eq!(assumes(&doc, name), json!(["pq", "qp", "z"]));
        }
    }
    let open = Q.replace("Q(n) by qp(k)", "");
    let doc = refused(&format!("{HEAD}{P}{open}"), "Still need Q(n)");
    assert_eq!(doc["proofs"][0]["waits"], json!(["allQ"]));
    assert_eq!(doc["specs"], json!([]));
}

#[test]
fn whoever_cites_one_takes_on_what_all_assume() {
    let q = Q.replace("Q(n) by z(n)", "false by bad");
    let user = "spec u { P(Z) } proof u { P(Z) by allP(Z)\ndone }";
    for src in [format!("{HEAD}{user}{P}{q}"), format!("{HEAD}{P}{q}{user}")] {
        let doc = checks(&src);
        for name in ["allP", "allQ", "u"] {
            assert_eq!(
                assumes(&doc, name),
                json!(["bad", "pq", "qp", "z"]),
                "{name}"
            );
        }
    }
}

#[test]
fn a_group_needs_one_shape_and_smaller_values() {
    let none = Q.replace("decreases n", "");
    refused(&format!("{HEAD}{P}{none}"), "The proof of `allQ` has none");
    let other = Q.replace("decreases n", "decreases n, n");
    refused(&format!("{HEAD}{P}{other}"), "same shape");
    // The same value again needs a lower rank, on the whole way round.
    let ranks = |p: usize, q: usize| {
        format!(
            "data N {{ Z, S(prev: N) }} predicate P(N) spec a(n: N) {{ P(n) }} spec b(n: N) {{ P(n) }}
            proof a {{ decreases n rank {p}\nP(n) by b(n)\ndone }}
            proof b {{ decreases n rank {q}\nP(n) by a(n)\ndone }}"
        )
    };
    for (p, q) in [(0, 0), (1, 0), (0, 1), (1, 1)] {
        refused(&ranks(p, q), "needs something smaller");
    }
    let one = "data N { Z, S(prev: N) } predicate P(N) postulate spec ps(n: N) { P(prev(n)) implies P(n) }
        postulate spec pz { P(Z) } spec a(n: N) { P(n) } spec b(n: N) { P(n) }
        proof a { decreases n rank 1\nP(n) by b(n)\ndone }
        proof b { decreases n rank 0
        match n { Z { P(n) by pz } S(k) { P(k) by a(k)\nP(n) by ps(n) } }\ndone }";
    let one = one.replace(
        "P(prev(n)) implies P(n)",
        "n is S implies P(prev(n)) implies P(n)",
    );
    refused(&one.replace("rank 1", "rank 0"), "needs something smaller");
    let _ = run(&one);
}

#[test]
fn another_proof_does_not_hide_a_circle() {
    let head = "data N { Z } predicate A spec a { A } spec b { A } postulate spec p { A }\n";
    let (ab, ba) = ("proof a { A by b\ndone }\n", "proof b { A by a\ndone }\n");
    let ap = "proof a { A by p\ndone }\n";
    // `a` stands by its own proof. The other may not lean on itself.
    for proofs in [[ab, ba, ap], [ap, ab, ba], [ba, ap, ab]] {
        refused(&(head.to_string() + &proofs.concat()), "`b` rests on `a`");
    }
    checks(&format!("{head}{ba}{ap}"));
}

// Only the whole file says what a statement rests on.
#[test]
fn the_order_of_proofs_does_not_decide() {
    let head = "predicate A predicate B postulate spec s { A } postulate spec a { A }
        postulate spec t { B } postulate spec b { B }\n";
    let s = "proof s { B by t\nA by a\ndone }\n";
    let (one, two) = (
        "proof t { B by b\ndone }\n",
        "proof t { A by s\nB by b\ndone }\n",
    );
    for proofs in [[s, one, two], [one, two, s], [one, s, two], [two, one, s]] {
        let src = head.to_string() + &proofs.concat();
        refused(
            &src,
            "`s` rests on `t`. `t` cannot be used in a proof of `t`",
        );
    }
    for proofs in [[s, one], [one, s]] {
        let doc = checks(&(head.to_string() + &proofs.concat()));
        assert_eq!(assumes(&doc, "s"), json!(["a", "b"]));
    }
}

#[test]
fn the_first_proof_counts_for_whoever_cites() {
    let head = "predicate A postulate spec x { A } postulate spec y { A }
        spec b { A } spec c { A }\n";
    let (x, y) = ("proof b { A by x\ndone }\n", "proof b { A by y\ndone }\n");
    let c = "proof c { A by b\ndone }\n";
    for (proofs, said) in [
        ([x, c, y], "x"),
        ([x, y, c], "x"),
        ([y, c, x], "y"),
        ([c, y, x], "y"),
    ] {
        let doc = checks(&(head.to_string() + &proofs.concat()));
        assert_eq!(assumes(&doc, "c"), json!([said]));
    }
}

#[test]
fn a_statement_called_refl_is_not_the_built_in_reason() {
    let head = "data N { Z } predicate P(N) postulate spec refl(n: N) { P(n) } spec a(n: N)";
    let doc = checks(&format!(
        "{head} {{ n = n }} proof a {{ n = n by refl\ndone }}"
    ));
    assert_eq!(assumes(&doc, "a"), json!([]));
    let doc = checks(&format!(
        "{head} {{ P(n) }} proof a {{ P(n) by refl(n)\ndone }}"
    ));
    assert_eq!(assumes(&doc, "a"), json!(["refl"]));
}

#[test]
fn terminates_may_name_a_member_that_is_not_cited() {
    let src = "data N { Z, S(p: N) } predicate P(N) postulate spec all(n: N) { P(n) }
        spec a(n: N) { P(n) } spec b(n: N) { P(n) } spec c(n: N) { P(n) }
        proof a { decreases n rank 2\nterminates c(S(n))\nP(n) by b(n)\ndone }
        proof b { decreases n rank 1\nP(n) by c(n)\ndone }
        proof c { decreases n\nmatch n { S(k) { P(k) by a(k) } else { } }\nP(n) by all(n)\ndone }";
    assert_eq!(assumes(&checks(src), "a"), json!(["all"]));
}

#[test]
fn a_file_without_data_types_may_cite_further_down() {
    let src = "predicate A spec a { A } spec b { A } postulate spec p { A }
        proof a { A by b\ndone } proof b { A by p\ndone }";
    let doc = checks(src);
    assert_eq!(assumes(&doc, "a"), json!(["p"]));
    let why = record_source(src).unwrap_err();
    assert!(why.contains("cites a statement further down"), "{why}");
    let circle = src.replace("A by p", "A by a");
    refused(&circle, "`a` and `b` use each other");
    // A postulate may stand below as well.
    let src = "predicate A spec a { A } proof a { A by p\ndone } postulate spec p { A }";
    assert_eq!(assumes(&checks(src), "a"), json!(["p"]));
}

#[test]
fn a_use_at_the_same_value_is_recorded() {
    let src = |cite: &str| {
        format!(
            "data N {{ Z, S(prev: N) }} postulate spec bad {{ false }}
            spec a(n: N) {{ false }} spec b(n: N) {{ false }}
            proof a {{ decreases n rank 1\nfalse by {cite}\ndone }}
            proof b {{ decreases n
            match n {{ S(k) {{ false by a(k) }} Z {{ false by bad }} }}\ndone }}"
        )
    };
    for cite in ["b(n)", "(b(n))"] {
        let doc = run(&src(cite));
        if doc["checked"] == true {
            assert_eq!(assumes(&doc, "a"), json!(["bad"]), "{cite}");
        }
    }
    assert_eq!(checks(&src("b(n)"))["checked"], true);
}
