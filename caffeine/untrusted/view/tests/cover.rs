#![forbid(unsafe_code)]
use caffeine_view::check_source;
use serde_json::{Value, json};

const ROUTE: &str = include_str!("../../../examples/routing.caf");
const COVER: &str = include_str!("../../../examples/cover.caf");
const DECL: &str = "predicate A() predicate B() predicate F()";
fn check(src: &str) -> Value {
    serde_json::from_str(&check_source(src, src.rfind("done").unwrap())).unwrap()
}

fn last(doc: &Value) -> &Value {
    doc["scope"]["tree"]["facts"]
        .as_array()
        .unwrap()
        .last()
        .unwrap()
}

#[test]
fn excluded_middle_uses_a_complete_opening_or_the_written_implications() {
    let doc = check(ROUTE);
    assert_eq!(doc["checked"], true, "{doc}");
    let row = last(&doc);
    assert_eq!(row["reading"], "cover");
    assert_eq!(row["scope"], 0);
    assert_eq!(row["reason"], "Urgent(x) or not Urgent(x)");
    assert_eq!(row["cited"], json!([]));
    assert_eq!(row["partners"], json!([[3, 2], [5, 4]]));
    assert_eq!(row["support"], json!([]));
    let missing = include_str!("../../../examples/routing.open.caf");
    let one = ROUTE.replace("    assume not Urgent(x)\n", "");
    assert_eq!(
        missing,
        one.replace("    not Urgent(x) implies Routed(x) by archive(x)\n", "")
    );
    assert_eq!(check(missing)["status"], "open");
    for src in [
        one,
        ROUTE.replace("assume Urgent(x)", ""),
        ROUTE
            .replace("assume Urgent(x)", "")
            .replace("assume not Urgent(x)", ""),
    ] {
        let doc = check(&src);
        assert_eq!(doc["checked"], true, "{doc}");
        assert_eq!(last(&doc)["reading"], "wide");
        assert_eq!(last(&doc)["cited"], json!([]));
        assert_eq!(last(&doc)["partners"], json!([[0], [1]]));
        assert_eq!(last(&doc)["discharged"], json!([]));
    }
    let unwritten = check(&ROUTE.replace("Routed(x) by lem(Urgent(x))", ""));
    assert_eq!(unwritten["checked"], true, "{unwritten}");
    for src in [
        ROUTE.replace("by lem(Urgent(x))", "by lem(Urgent(y))"),
        ROUTE.replace("by lem(Urgent(x))", "by lem(Urgent(x), Urgent(x))"),
        ROUTE.replace("not Urgent(x) implies Routed(x) by archive(x)", ""),
    ] {
        assert_eq!(check(&src)["checked"], false, "{src}");
    }
}

#[test]
fn direct_lem_requires_no_opening_and_licenses_none() {
    let src = format!(
        "{DECL} spec t {{ A() or not A() }} proof t {{
        A() or not A() by lem(A())
        done }}"
    );
    let doc = check(&src);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(last(&doc)["reading"], "wide");
    assert_eq!(last(&doc)["sources"], json!([]));
    assert_eq!(
        check(&src.replace("done", "assume A()\ndone"))["checked"],
        false
    );
    assert_eq!(
        check(&src.replace("lem(A())", "lem(B())"))["checked"],
        false
    );
    assert_eq!(
        check(&src.replace("A() or not A()", "A()"))["checked"],
        false
    );
    let compound = src
        .replace("A() or not A()", "(A() and B()) or not (A() and B())")
        .replace("lem(A())", "lem(A() and B())");
    assert_eq!(check(&compound)["checked"], true);
}

#[test]
fn ordinary_cover_needs_a_checked_disjunction() {
    let doc = check(COVER);
    assert_eq!(doc["checked"], true, "{doc}");
    let row = last(&doc);
    assert_eq!(row["reading"], "cover");
    assert_eq!(row["cited"], json!([0]));
    assert_eq!(row["partners"], json!([[4, 3], [6, 5]]));
    let open = include_str!("../../../examples/cover.open.caf");
    assert_eq!(check(open)["status"], "checked");
    let swapped = check(&COVER.replace("by A() or B()", "by B() or A()"));
    assert_eq!(last(&swapped)["partners"], json!([[6, 5], [4, 3]]));
    let flat = COVER.replace("assume A()", "").replace("assume B()", "");
    let doc = check(&flat);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(last(&doc)["reading"], "wide");
    assert_eq!(last(&doc)["cited"], json!([0]));
    assert_eq!(last(&doc)["partners"], json!([[1], [2]]));
    // Denying F forces not B, hence A from the split, and also not A.
    let detour = check(&COVER.replace("F() by A() or B()", "F() by lem(A())"));
    assert_eq!(detour["checked"], true, "{detour}");
    assert_eq!(last(&detour)["reading"], "wide");
    assert_eq!(last(&detour)["partners"], json!([[0], [1], [2]]));
    for src in [
        COVER.replace("A() or B() by either()", ""),
        COVER.replace("B() implies F()", "B() implies B()"),
        COVER
            .replace("predicate A()", "predicate C() predicate A()")
            .replace("B() implies F()", "B() implies C()"),
    ] {
        assert_eq!(check(&src)["checked"], false, "{src}");
    }
}

#[test]
fn an_explicit_cover_takes_precedence_over_a_flat_reading() {
    let src = format!(
        "{DECL}
        postulate spec either {{ A() or B() }}
        postulate spec left {{ A() implies B() }}
        postulate spec right {{ B() implies not A() }}
        postulate spec no {{ not A() }}
        spec t {{ B() }} proof t {{
            A() or B() by either()
            A() implies B() by left()
            B() implies not A() by right()
            assume A()
            assume B()
            B() by A() or B()
            done }}"
    );
    let doc = check(&src);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(last(&doc)["scope"], 0);
    assert_eq!(last(&doc)["reading"], "cover");
    let both = check(&src.replace("assume A()", "not A() by no()\nassume A()"));
    assert_eq!(both["checked"], true, "{both}");
    assert_eq!(last(&both)["reading"], "cover");
    let flat = src
        .replace("assume A()", "not A() by no()")
        .replace("assume B()", "");
    let doc = check(&flat);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(last(&doc)["reading"], "wide");
    assert_eq!(last(&doc)["partners"], json!([[3]]));
}

#[test]
fn flat_reading_associates_disjunction_without_supplying_missing_premises() {
    let nested = COVER.replace("B() implies F()", "A() implies (B() implies F())");
    assert_eq!(check(&nested)["checked"], false);
    let grouped = COVER
        .replace("predicate A()", "predicate C() predicate A()")
        .replace("A() or B()", "A() or (B() or C())")
        .replace("B() implies F()", "(B() or C()) implies F()")
        .replace("assume B()", "assume B() or C()");
    assert_eq!(check(&grouped)["checked"], true, "{grouped}");
    let flat = grouped.replace("by A() or (B() or C())", "by A() or B() or C()");
    let doc = check(&flat);
    assert_eq!(doc["checked"], true, "{doc}");
    assert_eq!(last(&doc)["reading"], "wide");
    let incomplete = grouped.replace("by A() or (B() or C())", "by A() or B()");
    let incomplete = check(&incomplete);
    // The line holds under A only. `done` uses the implications instead.
    assert_eq!(last(&incomplete)["scope"], 1, "{incomplete}");
    assert_eq!(incomplete["checked"], true, "{incomplete}");
}

// A side can be opened or stated as a row. Only opening it supposes something.
// One side that uses its case is enough to need the split.
#[test]
fn each_side_of_a_split_may_be_opened_or_stated() {
    let program = |rows: &str, lines: &str| {
        let src = format!(
            "predicate A predicate B predicate J predicate F
            postulate spec either {{ A or B }}
            postulate spec left {{ A implies F }}
            postulate spec right {{ B implies F }}
            postulate spec other {{ A implies J }}
            postulate spec beside {{ B implies J }}
            postulate spec known {{ F }}
            spec t {{ F }} proof t {{
            A or B by either\nA implies J by other\n{rows}\n{lines}
            F by A or B
            done }}"
        );
        let doc = check(&src);
        assert_eq!(doc["checked"], true, "{doc}");
        last(&doc).clone()
    };
    let right = "B implies F by right";
    for (lines, reading, supposed) in [
        ("assume A\nA implies F by left", "wide", 0),
        ("assume A\nF by left\nassume B", "cover", 2),
    ] {
        let row = program(right, lines);
        assert_eq!(row["reading"], reading, "{lines}: {row}");
        let discharged = row["discharged"].as_array().unwrap();
        assert_eq!(discharged.len(), supposed, "{lines}: {row}");
    }
    let row = program(
        "F by known\nB implies J by beside",
        "assume A\nF by left\nassume B",
    );
    assert_eq!(row["reading"], "cover", "{row}");
    let notices = row["notices"].as_array().unwrap();
    assert!(notices.iter().all(|n| n["severity"] != "warning"), "{row}");
}
