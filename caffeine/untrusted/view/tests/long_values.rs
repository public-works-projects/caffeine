//! R-STEPS-11. Lines about long written-out values. Each value gives an
//! equation for each of its parts, and every line looks at them all.
use serde_json::Value;

const APPEND: &str = "sort T
data List { Nil, Cons(head: T, tail: List) }
function append(List, List) -> List
def spec append(p: List, q: List) {
    match p {
        Nil { append(p, q) = q }
        Cons(x, r) { append(p, q) = Cons(x, append(r, q)) }
    }
}
";

fn list(from: usize, size: usize, end: &str) -> String {
    (from..size)
        .rev()
        .fold(end.to_owned(), |rest, i| format!("Cons(a{i}, {rest})"))
}

// One line for each element, from the last to the first.
fn append(size: usize, result: &str, last: &str) -> Value {
    let names: String = (0..size).map(|i| format!("a{i}: T, ")).collect();
    let line = |i, end: &str| {
        format!(
            "append({}, q) = {}",
            list(i, size, "Nil"),
            list(i, size, end)
        )
    };
    let mut text = format!(
        "{APPEND}spec c({names}q: List) {{ {} }}\nproof c {{\n",
        line(0, result)
    );
    for i in (0..=size).rev() {
        let end = if i == 0 { result } else { "q" };
        let by = list(i, size, "Nil");
        text += &format!("    {} by append({by}, q)\n", line(i, end));
    }
    text += &format!("{last}    close\n}}\n");
    serde_json::from_str(&caffeine_view::check_source(&text, text.len())).expect("a reply")
}

#[test]
fn a_line_about_a_long_list_is_checked() {
    for size in [1, 10, 11, 14] {
        assert_eq!(append(size, "q", "")["checked"], true, "{size}");
    }
}

#[test]
fn a_false_line_about_a_long_list_is_refused_for_what_it_says() {
    for size in [1, 10, 11, 14] {
        let reply = append(size, "Nil", "");
        assert_eq!(reply["status"], "open", "{size}");
    }
}

// The second try cannot tell that a citation plays no part, so it never says so.
#[test]
fn an_idle_citation_on_a_long_line_is_not_judged() {
    for (size, status) in [(1, "open"), (11, "unsupported")] {
        let end = list(0, size, "q");
        let line = format!("append({}, q) = {end}", list(0, size, "Nil"));
        let reply = append(size, "q", &format!("    {line} by append(Nil, q)\n"));
        assert_eq!(reply["status"], status, "{size}");
    }
}
