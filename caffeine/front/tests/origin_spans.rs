#![forbid(unsafe_code)]

use caffeine_front::session::run_with_solver;
use serde_json::Value;

fn inspect(source: &str, suggest: bool) -> Value {
    run_with_solver(source, suggest, |_| Err("no solver evidence".into())).unwrap()
}

fn span<'a>(source: &'a str, page: &Value, origin: &str) -> Option<&'a str> {
    let descriptions = page["origins"].as_array().unwrap();
    let ranges = page["origin_spans"].as_array().unwrap();
    assert_eq!(descriptions.len(), ranges.len());
    let index = descriptions
        .iter()
        .position(|item| item.as_str().is_some_and(|text| text.starts_with(origin)))
        .unwrap_or_else(|| panic!("missing {origin} in {descriptions:?}"));
    let range = &ranges[index];
    if range.is_null() {
        return None;
    }
    let start = range["start"].as_u64().unwrap() as usize;
    let end = range["end"].as_u64().unwrap() as usize;
    Some(&source[start..end])
}

#[test]
fn authored_assertions_use_utf8_byte_offsets() {
    let source = "// λ establishes a byte/scalar difference
spec reflexive(α: Int) { α <= α }
postulate reflexive
spec main(α: Int) {
    lower: 1 <= α
    α <= 10
    show 1 <= α
}
proof main {
    use reflexive(α)
    close 1 <= α
    close
}";
    let source = source.replace('\n', "\r\n");
    let reply = inspect(&source, false);
    let page = &reply["cases"][0];
    for (origin, text) in [
        ("Premise lower", "lower: 1 <= α"),
        ("Unlabelled premise", "α <= 10"),
        ("use reflexive", "use reflexive(α)"),
        ("Checked statement 1", "close 1 <= α"),
        ("Negated goal", "show 1 <= α"),
    ] {
        assert_eq!(span(&source, page, origin), Some(text));
    }
}

#[test]
fn shorthand_goals_and_authored_open_checks_have_distinct_spans() {
    let source = "spec main(n: Int) { n <= n }
proof main {
    close n = 0
    close
}";
    let reply = inspect(source, false);
    assert_eq!(
        span(source, &reply["cases"][0], "Negated goal"),
        Some("close n = 0")
    );

    let shortened = source.replace("    close n = 0\n", "");
    let reply = inspect(&shortened, false);
    assert_eq!(
        span(&shortened, &reply["cases"][0], "Negated goal"),
        Some("n <= n")
    );
}

#[test]
fn tentative_checks_keep_authored_origins_in_submitted_coordinates() {
    let source = "// λ before the use
spec down(n: Int) {
    floor: 0 <= n
    show true
}
proof down {
    decreases n
    arith smaller: n - 1 < n by norm
    use down(n - 1)
    close 0 <= n
    close n = 0
    close
}";
    let reply = inspect(source, true);
    let decrease = &reply["cases"][0];
    assert!(!decrease["lines"].as_array().unwrap().is_empty(), "{reply}");
    assert_eq!(decrease["origin_spans"].as_array().unwrap().len(), 0);
    let page = &reply["cases"][1];
    assert_eq!(span(source, page, "Checked statement 1"), None);
    assert_eq!(
        span(source, page, "Checked statement 2"),
        Some("close 0 <= n")
    );
    assert_eq!(span(source, page, "use down"), Some("use down(n - 1)"));
    assert_eq!(span(source, page, "Negated goal"), Some("close n = 0"));
}

#[test]
fn a_shared_checkpoint_and_a_local_checkpoint_use_their_own_scopes() {
    let source = "spec main(n: Int) {
    h: 0 <= n
    show n = 0
}
proof main {
    close 0 <= n
    if n = 0 { close } else {
        close (0 <= n)
        close
    }
}";
    let reply = inspect(source, false);
    let page = reply["cases"]
        .as_array()
        .unwrap()
        .iter()
        .find(|page| page["name"] == "else")
        .unwrap();
    assert_eq!(
        span(source, page, "Shared checked statement 1"),
        Some("close 0 <= n")
    );
    assert_eq!(
        span(source, page, "Checked statement 1"),
        Some("close (0 <= n)")
    );
    assert_eq!(span(source, page, "Branch guard"), Some("n = 0"));
}

#[test]
fn equation_names_still_reveal_the_authored_function_call() {
    let source = "function double(Int) -> Int
spec double_eq(x: Int) { double(x) = x + x }
defined double by double_eq
spec squared(x: Int) { double(x)*double(x) = 4*x*x }
proof squared {
    use double(x)
    close
}";
    let reply = inspect(source, false);
    assert_eq!(
        span(source, &reply["cases"][0], "use double_eq"),
        Some("use double(x)")
    );
}
