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
    assert_eq!(page["preview_effects"].as_array().unwrap().len(), 1);
    assert_eq!(reply["status"], "open");
    assert_eq!(
        checked(&reply),
        DIRECT.replace(call, &format!("{line}\n    {call}"))
    );
}

#[test]
fn repeated_decreases_keep_distinct_original_use_ranges() {
    let first = "use down(n - 1)";
    let second = "use down(n - 2)";
    let src = DIRECT.replace(
        first,
        &format!("{first}\n    arith twice: n - 2 < n by norm\n    {second}"),
    );
    let reply = inspect(&src, true);
    let first = decrease_page(&reply, 0, &src, first);
    let second = decrease_page(&reply, 1, &src, second);
    assert_ne!(
        first["decrease"]["statement"],
        second["decrease"]["statement"]
    );
    assert_eq!(second["dependencies"][0], "down");
    assert_eq!(checked(&reply).matches("close ").count(), 2);
}

#[test]
fn a_later_row_does_not_justify_the_blocked_use() {
    let call = "use down(n - 1)";
    let src = DIRECT.replace(
        "arith smaller: n - 1 < n by norm\n    use down(n - 1)",
        "use down(n - 1)\n    arith smaller: n - 1 < n by norm",
    );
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
    if 0 <= n and n - 1 < n { use down(n - 1)
    close } else { close }
}"
    .replace('\n', "\r\n");
    let reply = inspect(&src, true);
    let page = decrease_page(&reply, 0, &src, "use down(n - 1)");
    assert_eq!(page["name"], "if");
    let expected = src.replace(
        "{ use",
        &format!(
            "{{ \r\n        {}\r\n    use",
            page["lines"][0].as_str().unwrap()
        ),
    );
    assert_eq!(checked(&reply), expected);
}

#[test]
fn the_final_gate_rejects_a_preview_with_an_open_sibling() {
    let src = format!("predicate P(Int)\n{}", DIRECT).replace(
        "    arith smaller: n - 1 < n by norm\n    use down(n - 1)\n    close",
        "    if P(n) {\n        arith smaller: n - 1 < n by norm\n        use down(n - 1)\n        close\n    } else {\n        use down(n - 1)\n        close\n    }",
    );
    let reply = inspect(&src, true);
    assert_eq!(
        decrease_page(&reply, 0, &src, "use down(n - 1)")["name"],
        "if"
    );
    assert_eq!(
        decrease_page(&reply, 1, &src, "use down(n - 1)")["name"],
        "else"
    );
    assert_eq!(reply["cases"][0]["lines"].as_array().unwrap().len(), 1);
    assert!(reply["cases"][1]["lines"].as_array().unwrap().is_empty());
    assert!(reply["proposal"].is_null());
}

#[test]
fn inserting_a_decrease_cannot_retarget_private_working_silently() {
    let source = DIRECT.replace("show true", "show n < 0").replace(
        "    use down(n - 1)",
        "    arith hidden: 0 <= n by lin 1 @goal\n    use down(n - 1)",
    );
    let reply = inspect(&source, true);
    let page = decrease_page(&reply, 0, &source, "use down(n - 1)");
    assert!(page["lines"].as_array().unwrap().is_empty());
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
