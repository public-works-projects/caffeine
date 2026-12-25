#![forbid(unsafe_code)]

use caffeine_steps::check_source;
use serde_json::Value;

fn check(source: &str) -> Value {
    serde_json::from_str(&check_source(source, source.len())).unwrap()
}

#[test]
fn a_large_shared_guard_does_not_require_distributing_its_negation() {
    let n = 80;
    let declarations: String = (0..=n).map(|i| format!("predicate P{i}\n")).collect();
    let guard = (0..n)
        .map(|i| format!("(not P{i} or P{})", i + 1))
        .collect::<Vec<_>>()
        .join(" and ");
    let links: String = (0..n).map(|i| format!("P{} by P{i}\n", i + 1)).collect();
    let src = format!(
        "{declarations} spec t {{ ({guard}) implies (P0 implies P{n}) }}
        proof t {{ assume {guard}\nassume P0\n{links}close }}"
    );
    assert_eq!(check(&src)["status"], "checked");
    let missing = src.replace("P40 by P39\n", "");
    assert_eq!(check(&missing)["status"], "open");
}

#[test]
fn the_unit_of_a_negated_iff_can_be_cited_without_copying_it() {
    let src = "
        predicate A predicate B
        postulate spec unit { not (A iff false) }
        postulate spec link { A implies B }
        spec t { B }
        proof t {
            not (A iff false) by unit
            A implies B by link
            B by A
            close
        }";
    assert_eq!(check(src)["status"], "checked");
    assert_eq!(
        check(&src.replace("not (A iff false) by unit", ""))["status"],
        "open"
    );
}

#[test]
fn written_ordered_paths_cover_without_distributing_the_whole_split() {
    let n = 12;
    let tests: String = (0..n).map(|i| format!("predicate A{i}\n")).collect();
    let mut rules = String::new();
    let mut arms = String::new();
    let mut failed = Vec::new();
    let mut paths = Vec::new();
    for i in 0..=n {
        let last = i == n;
        let mut path = failed.clone();
        let heading = if last {
            "else".to_owned()
        } else {
            format!("A{i}")
        };
        if !last {
            path.push(heading.clone());
            failed.push(format!("not {heading}"));
        }
        let path = path.join(" and ");
        paths.push(format!("({path})"));
        rules += &format!("postulate spec r{i} {{ ({path}) implies P }}\n");
        arms += &format!("{heading} {{ P by r{i} }}\n");
    }
    let reason = paths.join(" or ");
    let src = format!(
        "{tests} predicate P\n{rules} spec t {{ P }}\n
         proof t {{ cases {{ {arms} }}\nP by {reason}\nclose }}"
    );
    assert_eq!(check(&src)["status"], "checked");
    assert_eq!(check(&src.replace("P by r12", ""))["checked"], false);
}

#[test]
fn a_direct_step_preserves_the_earlier_witness_needed_for_export() {
    for (rule, row) in [("P iff (R and S)", "P iff (R and S)"), ("not P", "not P")] {
        let src = format!(
            "predicate P predicate R predicate S predicate A
             postulate spec p {{ P }}
             postulate spec earlier {{ {rule} }}
             postulate spec link {{ A implies (P implies R) }}
             spec t {{ R }}
             proof t {{
                P by p
                {row} by earlier
                A implies (P implies R) by link
                if A {{
                    R by P
                    unrestrict R
                }}
                close
             }}"
        );
        assert_eq!(check(&src)["status"], "checked", "{src}");
    }
}
