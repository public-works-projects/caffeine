#![forbid(unsafe_code)]

use caffeine_front::{service::check_source, session::run_with_solver};
use serde_json::Value;

const DIRECT: &str = "// λ before the use
spec down(n: Int) {
    floor: 0 <= n
    show true
}
proof down {
    decreases n
    arith smaller: n - 1 < n by norm
    use down(n - 1)
    close
}";

const OPAQUE: &str = "function f(Int) -> Int
spec lower(n: Int) { f(n) < n }
postulate lower
spec down(n: Int) {
    floor: 0 <= n
    show true
}
proof down {
    decreases n
    use down(f(n))
    close
}";

fn inspect(source: &str, suggest: bool) -> Value {
    run_with_solver(source, suggest, |_| {
        panic!("a decrease uses only its replayed prefix")
    })
    .unwrap()
}

fn checked(result: &Value) -> &str {
    let proposed = result["proposal"]
        .as_str()
        .expect("checked source proposal");
    let reply: Value = serde_json::from_str(&check_source(proposed)).unwrap();
    assert_eq!(reply["status"], "checked", "{reply}");
    proposed
}

fn decrease_page<'a>(result: &'a Value, index: usize, source: &str, call: &str) -> &'a Value {
    let page = &result["cases"][index];
    let range = &page["source_range"];
    let start = range["start"].as_u64().unwrap() as usize;
    let end = range["end"].as_u64().unwrap() as usize;
    assert_eq!(&source[start..end], call);
    assert_eq!(page["decrease"]["line"], source[..start].lines().count());
    assert_eq!(page["check_index"], Value::Null);
    assert_eq!(page["smt"], "");
    assert_eq!(page["solver"], "");
    assert_eq!(page["checked"], false);
    page
}

#[test]
fn missing_decrease_uses_the_established_rows_and_preserves_input_status() {
    let call = "use down(n - 1)";
    let read_only = inspect(DIRECT, false);
    let page = decrease_page(&read_only, 0, DIRECT, call);
    assert!(page["lines"].as_array().unwrap().is_empty());
    assert!(read_only["proposal"].is_null());
    let reply = inspect(DIRECT, true);
    let page = decrease_page(&reply, 0, DIRECT, call);
    let statement = page["decrease"]["statement"].as_str().unwrap();
    let line = format!("close {statement}");
    assert_eq!(page["lines"][0], line, "{reply}");
    assert!(page["arithmetic_origin"].is_null());
    assert_eq!(page["preview_effects"].as_array().unwrap().len(), 1);
    assert_eq!(reply["status"], "open");
    assert_eq!(
        checked(&reply),
        DIRECT.replace(call, &format!("{line}\n    {call}"))
    );
}

#[test]
fn a_decrease_can_add_arithmetic_and_the_whole_check_together() {
    let call = "use down(n - 1)";
    let src = DIRECT.replace("    arith smaller: n - 1 < n by norm\n", "");
    let reply = inspect(&src, true);
    let page = decrease_page(&reply, 0, &src, call);
    assert_eq!(page["arithmetic_origin"]["kind"], "source");
    let [arith, close] = page["lines"].as_array().unwrap().as_slice() else {
        panic!("expected arithmetic followed by a close: {reply}");
    };
    let arith = arith.as_str().unwrap();
    let close = close.as_str().unwrap();
    assert!(arith.starts_with("arith ") && arith.ends_with(" by norm"));
    assert!(close.starts_with("close "));
    assert_eq!(page["preview_effects"].as_array().unwrap().len(), 2);
    assert_eq!(
        checked(&reply),
        src.replace(call, &format!("{arith}\n    {close}\n    {call}"))
    );
    for removed in [arith, close] {
        let partial = checked(&reply).replace(&format!("    {removed}\n"), "");
        let check: Value = serde_json::from_str(&check_source(&partial)).unwrap();
        assert_eq!(check["status"], "open", "{check}");
    }
}

#[test]
fn a_decrease_can_combine_two_ambient_rows() {
    let call = "use down(f(n))";
    let src = OPAQUE
        .replace("spec lower(n: Int) { f(n) < n }\npostulate lower\n", "")
        .replace(
            "    floor: 0 <= n",
            "    floor: 0 <= n\n    upper: f(n) <= 0\n    positive: 0 < n",
        );
    let reply = inspect(&src, true);
    let page = decrease_page(&reply, 0, &src, call);
    assert_eq!(page["arithmetic_origin"]["kind"], "source");
    let line = page["lines"][0].as_str().unwrap();
    assert!(
        line.contains(" by lin ") && line.contains("upper") && line.contains("positive"),
        "{line}"
    );
    assert!(!line.contains("@goal"), "{line}");
    assert!(checked(&reply).contains(line));
}

#[test]
fn repeated_decreases_keep_distinct_original_use_ranges() {
    let first = "use down(n - 1)";
    let second = "use down(n - 2)";
    let src = DIRECT
        .replace("    arith smaller: n - 1 < n by norm\n", "")
        .replace(first, &format!("{first}\n    {second}"));
    let reply = inspect(&src, true);
    let first = decrease_page(&reply, 0, &src, first);
    let second = decrease_page(&reply, 1, &src, second);
    assert_ne!(
        first["decrease"]["statement"],
        second["decrease"]["statement"]
    );
    assert_eq!(first["arithmetic_origin"]["kind"], "source");
    assert_eq!(second["arithmetic_origin"]["kind"], "source");
    let label = |page: &Value| {
        page["lines"][0]
            .as_str()
            .unwrap()
            .split_once(':')
            .unwrap()
            .0
            .to_owned()
    };
    assert_ne!(label(first), label(second));
    assert_eq!(second["dependencies"][0], "down");
    assert_eq!(checked(&reply).matches("close ").count(), 2);
}

#[test]
fn a_later_row_does_not_justify_the_blocked_use() {
    let call = "use down(f(n))";
    let src = OPAQUE.replace(call, &format!("{call}\n    use lower(n)"));
    let reply = inspect(&src, true);
    let page = decrease_page(&reply, 0, &src, call);
    assert!(page["lines"].as_array().unwrap().is_empty());
    assert!(reply["proposal"].is_null());
}

#[test]
fn a_shared_prefix_can_fork_after_the_blocked_use_commits() {
    let src = format!("predicate P(Int)\n{}", DIRECT)
        .replace("    close\n}", "    if P(n) { close } else { close }\n}");
    let reply = inspect(&src, true);
    assert_eq!(
        decrease_page(&reply, 0, &src, "use down(n - 1)")["name"],
        "Direct"
    );
    assert_eq!(reply["cases"][1]["name"], "if");
    assert_eq!(reply["cases"][2]["name"], "else");
    assert!(checked(&reply).contains("    if P(n) { close } else { close }"));
}

#[test]
fn an_inline_block_in_crlf_source_keeps_the_use_and_line_endings() {
    let src = "spec down(n: Int) { true }
proof down {
    decreases n
    if 0 <= n { use down(n - 1)
    close } else { close }
}"
    .replace('\n', "\r\n");
    let reply = inspect(&src, true);
    let page = decrease_page(&reply, 0, &src, "use down(n - 1)");
    assert_eq!(page["name"], "if");
    assert_eq!(page["lines"].as_array().unwrap().len(), 2);
    let expected = src.replace(
        "{ use",
        &format!(
            "{{ \r\n        {}\r\n        {}\r\n    use",
            page["lines"][0].as_str().unwrap(),
            page["lines"][1].as_str().unwrap(),
        ),
    );
    assert_eq!(checked(&reply), expected);
}

#[test]
fn the_final_gate_rejects_a_preview_with_an_open_sibling() {
    let call = "use down(f(n))";
    let src = format!("predicate P(Int)\n{OPAQUE}").replace(
        "    use down(f(n))\n    close",
        "    if P(n) {\n        use lower(n)\n        use down(f(n))\n        close\n    } else {\n        use down(f(n))\n        close\n    }",
    );
    let reply = inspect(&src, true);
    assert_eq!(decrease_page(&reply, 0, &src, call)["name"], "if");
    assert_eq!(decrease_page(&reply, 1, &src, call)["name"], "else");
    assert_eq!(reply["cases"][0]["lines"].as_array().unwrap().len(), 1);
    assert!(reply["cases"][1]["lines"].as_array().unwrap().is_empty());
    assert!(reply["cases"][0]["preview_effects"].is_null());
    assert!(reply["proposal"].is_null());
}

#[test]
fn inserting_a_decrease_cannot_retarget_private_working_silently() {
    let source = DIRECT.replace("show true", "show n < 0").replace(
        "arith smaller: n - 1 < n by norm",
        "arith hidden: 0 <= n by lin 1 @goal",
    );
    let reply = inspect(&source, true);
    let page = decrease_page(&reply, 0, &source, "use down(n - 1)");
    assert!(page["lines"].as_array().unwrap().is_empty());
    assert!(reply["proposal"].is_null());
}

#[test]
fn a_private_row_before_a_split_cannot_supply_a_decrease_after_it() {
    let src = "spec down(n: Int) { n < 0 }
proof down {
    decreases n
    arith hidden: 0 <= n by lin 1 @goal
    if n = n {
        use down(n - 1)
        close
    } else { close }
}";
    let reply = inspect(src, true);
    let page = decrease_page(&reply, 0, src, "use down(n - 1)");
    assert!(page["lines"].as_array().unwrap().is_empty());
    assert!(page["arithmetic_origin"].is_null());
    assert!(reply["proposal"].is_null());
}

#[test]
fn an_arithmetic_step_can_establish_one_path_through_a_disjunctive_decrease() {
    let src = "spec lex(x: Int, y: Int, u: Int, v: Int) {
    floor: 0 <= x
    upper: y <= 0
    positive: 0 < x
    show true
}
proof lex {
    decreases x, u
    use lex(y, y, v, v)
    close
}";
    let reply = inspect(src, true);
    let page = decrease_page(&reply, 0, src, "use lex(y, y, v, v)");
    let Some((close, arithmetic)) = page["lines"].as_array().unwrap().split_last() else {
        panic!("expected arithmetic followed by a close: {reply}");
    };
    assert!(!arithmetic.is_empty());
    assert!(
        arithmetic
            .iter()
            .all(|line| line.as_str().unwrap().contains(" by lin "))
    );
    assert!(close.as_str().unwrap().contains(" or "));
    checked(&reply);
}

#[test]
fn arithmetic_repairs_share_the_existing_decrease_edit_limit() {
    let mut src = DIRECT
        .split_once("    arith smaller:")
        .unwrap()
        .0
        .to_string();
    for offset in 1..=33 {
        src.push_str(&format!("    use down(n - {offset})\n"));
    }
    src.push_str("    close\n}");
    let reply = inspect(&src, true);
    let pages = reply["cases"].as_array().unwrap();
    assert_eq!(pages.len(), 33);
    assert!(
        pages[..32]
            .iter()
            .all(|page| page["lines"].as_array().unwrap().len() == 2)
    );
    assert!(pages[32]["lines"].as_array().unwrap().is_empty());
    assert!(pages[32]["notes"][0].as_str().unwrap().contains("limit"));
    assert!(reply["proposal"].is_null());
}

#[test]
fn an_exhausted_prefix_does_not_select_the_final_offer_slot() {
    let mut source = String::from("spec down(n: Int) { true }\nproof down {\n    decreases n\n");
    for i in 0..4097 {
        source.push_str(&format!("    arith a{i}: 0 = 0 by norm\n"));
    }
    source.push_str("    use down(n - 1)\n    close\n}");
    let result = inspect(&source, true);
    let page = &result["cases"][0];
    assert_eq!(page["checked"], false);
    assert!(page["source_range"].is_null());
    assert_eq!(page["smt"], "");
    assert!(page["diagnostic"].as_str().unwrap().contains("budget"));
    assert!(result["proposal"].is_null());
}

#[test]
fn even_a_valid_zero_coefficient_must_keep_its_authored_target() {
    let source = "spec high(n: Int) {
    floor: 0 <= n
    show 0 <= n
}
spec low(n: Int) {
    floor: 0 <= n
    show true
}
proof high {
    decreases n rank 1
    arith neutral: 0 = 0 by lin 0 @goal
    use low(n)
    close
}
proof low {
    decreases n
    arith smaller: n - 1 < n by norm
    close 0 <= n and n - 1 < n
    use high(n - 1)
    close
}";
    let result = inspect(source, true);
    assert!(result["proposal"].is_null(), "{result}");
    assert!(result["cases"][0]["notes"].to_string().contains("@goal"));
    let explicit = source.replace(
        "    use low(n)",
        "    arith weak: n <= n by norm\n    close n <= n\n    use low(n)",
    );
    let answer: Value = serde_json::from_str(&check_source(&explicit)).unwrap();
    assert_eq!(answer["checked"], true, "{answer}");
}
