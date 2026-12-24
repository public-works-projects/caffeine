// The same L0 corpus runs via the native process transport and the
// Emscripten linked API. Preserve earlier proofs and every later use.
use serde_json::Value;

macro_rules! trial {
    ($file:literal, $name:literal, $rules:literal) => {
        (
            $file,
            include_str!(concat!("../../../examples/steps/", $file, ".caf")),
            $name,
            $rules,
        )
    };
}

pub fn survey(mut find: impl FnMut(&str) -> String) {
    let mut checked = 0;
    let mut unsat = 0;
    let trials = [
        trial!("both", "trial", "both, supply"),
        trial!("branches", "branches", "finish"),
        trial!("chains", "both", "px, fin"),
        trial!("clauses", "never", "excl"),
        trial!("clauses", "backwards", "pq"),
        trial!("clauses", "hidden", "pq, qr"),
        trial!("cover", "result", "either, left, right"),
        trial!("dead", "out", "either, ax, anx, right"),
        trial!("either", "either", ""),
        trial!("iff", "equivalent", "forward, backward"),
        trial!("iff", "rewritten", "equivalent, either"),
        trial!("lifting", "lifting", "pq, seed, finish"),
        trial!("local", "local", "both, supply"),
        trial!("oneToOne", "oneToOne", "undo"),
        trial!("partners", "example", "seed, pq"),
        trial!("parts", "parts", "pair, finish"),
        trial!("refl", "sameResult", ""),
        trial!("refl", "symmetry", ""),
        trial!("replace", "replace", "pair, equal"),
        trial!("routing", "route", "expedite, archive"),
        trial!("transport", "transport", "link, lift, reach"),
        trial!("twice", "twice", "step"),
        trial!("twop", "both", "px, fin"),
    ];
    for (file, original, name, offers) in trials {
        let header = format!("proof {name} {{\n");
        let (before, rest) = original.split_once(&header).unwrap();
        let (_, after) = rest.split_once('}').unwrap();
        let settings = if offers.is_empty() {
            String::new()
        } else {
            format!("    allow {offers}\n")
        };
        let src = format!("{before}{header}{settings}    close\n}}{after}");
        let r: Value = serde_json::from_str(&find(&src)).unwrap();
        let page = &r["cases"][0];
        assert_eq!(page["solver_result"]["answer"], "unsat", "{name} {r}");
        unsat += 1;
        let proposal = r["proposal"]
            .as_str()
            .unwrap_or_else(|| panic!("{name} {r}"));
        let replay: Value = serde_json::from_str(&caffeine_front::service::suggest_steps_source(
            proposal,
            |_| panic!("unexpected solver call"),
        ))
        .unwrap();
        assert_eq!(replay["checked"], true, "{proposal}");
        checked += 1;
        if file == "twop" {
            assert_eq!(
                page["lines"],
                serde_json::json!([
                    "assume P(a)",
                    "assume Q(a)",
                    "assume P(a)",
                    "X(a) by px(a)",
                    "R(a) by fin(a)"
                ])
            );
        }
    }
    println!("L0 checked {checked}/{unsat}");
    assert_eq!(checked, 23);
}
