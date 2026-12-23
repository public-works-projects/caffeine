//! Inspection only. A unique normalized match identifies an equivalent query
//! row or one side of an equality. Solver preprocessing can use other premises.
use super::{Row, as_row, decode, terms};
use caffeine_kernel::Obligation;
use serde_json::{Value, json};

pub(in crate::session) fn link_assertions(
    goal: &Obligation,
    parsed: &str,
    count: usize,
    events: &mut [Value],
) {
    let mut arithmetic = events
        .iter_mut()
        .filter(|event| {
            event["kind"] == "arithmetic"
                && matches!(
                    event["data"]["kind"].as_str(),
                    Some("linear_conflict" | "derived_bound" | "integer_cut")
                )
        })
        .take(16)
        .peekable();
    if arithmetic.peek().is_none() || count > 256 || parsed.len() > 256 * 1024 {
        return;
    }
    let Ok(mut roots) = serde_json::from_str::<Vec<Value>>(parsed) else {
        return;
    };
    if roots
        .last()
        .is_some_and(|root| root.get("datatypes").is_some())
    {
        roots.pop();
    }
    if roots.len() != count {
        return;
    }
    let assertions: Vec<_> = roots.iter().map(|root| parsed_row(goal, root)).collect();
    let real: Vec<_> = roots
        .iter()
        .map(|root| super::real::parsed(goal, root))
        .collect();
    for event in arithmetic {
        link_rows(goal, &mut event["data"], &assertions, &real);
    }
}

fn link_rows(
    goal: &Obligation,
    data: &mut Value,
    assertions: &[Option<Row>],
    real: &[Option<super::super::real::Row>],
) {
    let (Some(terms), Some(records)) = (data["terms"].as_array(), data["rows"].as_array()) else {
        return;
    };
    if records.len() > 24 {
        return;
    }
    let links: Vec<_> = records
        .iter()
        .enumerate()
        .filter_map(|(i, record)| {
            if record.get("assertion").is_some() {
                return None;
            }
            if data["kind"] != "integer_cut"
                && let Some((index, binding)) = super::real::link(goal, terms, record, real)
            {
                return Some((i, index, binding));
            }
            let row = decode(goal, terms, record)?;
            let (index, binding) = unique(assertions, &row)?;
            Some((i, index, binding))
        })
        .collect();
    for (i, index, binding) in links {
        data["rows"][i]["assertion"] = json!(index);
        data["rows"][i]["binding"] = json!(binding);
    }
}

fn parsed_row(goal: &Obligation, root: &Value) -> Option<Row> {
    if let [tag, name, kind, sort, args] = root.as_array()?.as_slice()
        && tag == "app"
        && name == "not"
        && kind == 265
        && sort == "Bool"
    {
        let [atom] = args.as_array()?.as_slice() else {
            return None;
        };
        return as_row(goal, &terms::read(goal, atom, 16)?)?.negated();
    }
    as_row(goal, &terms::read(goal, root, 16)?)
}

fn unique(assertions: &[Option<Row>], row: &Row) -> Option<(usize, &'static str)> {
    let reverse = if row.equality {
        None
    } else {
        row.poly.scale(&(-1).into())
    };
    let mut matches = assertions
        .iter()
        .enumerate()
        .filter_map(|(index, candidate)| {
            let candidate = candidate.as_ref()?;
            if candidate == row {
                return Some((index, "normalized"));
            }
            // An equality can support either closed half-space. The link
            // identifies a possible source, never an exact solver dependency.
            if !row.equality
                && candidate.equality
                && (candidate.poly == row.poly || Some(&candidate.poly) == reverse.as_ref())
            {
                return Some((index, "equality_side"));
            }
            None
        });
    let first = matches.next()?;
    matches.next().is_none().then_some(first)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse;
    use caffeine_kernel::close_cases;

    #[test]
    fn ambiguous_equality_sides_have_no_display_origin() {
        let polynomial = super::super::Polynomial::atom("x".into());
        let equality = Row {
            poly: polynomial.clone(),
            equality: true,
        };
        let half = Row {
            poly: polynomial,
            equality: false,
        };
        let opposite = Row {
            poly: half.poly.scale(&(-1).into()).unwrap(),
            equality: false,
        };
        let assertions = [Some(equality.clone()), Some(half.clone())];
        assert_eq!(unique(&assertions[..1], &half), Some((0, "equality_side")));
        assert_eq!(
            unique(&assertions[..1], &opposite),
            Some((0, "equality_side"))
        );
        assert_eq!(unique(&assertions, &half), None);
        assert_eq!(unique(&assertions[1..], &equality), None);
    }

    #[test]
    fn links_only_unique_antecedents_of_a_bound_or_cut() {
        let doc = parse("spec demo(x: Int) { false }\nproof demo { close }").unwrap();
        let goal = close_cases(&doc.decls, "demo").unwrap().remove(0).goal;
        let bound = |value: &str| {
            json!([
                "app",
                ">=",
                515,
                "Bool",
                [
                    ["app", "x", 49167, "Int", []],
                    ["app", value, 512, "Int", []]
                ]
            ])
        };
        let atoms = [bound("1"), bound("2"), bound("3"), bound("4")];
        let negated = json!(["app", "not", 265, "Bool", [atoms[2]]]);
        let parsed = json!([atoms[0], atoms[1], atoms[1], negated, atoms[3]]).to_string();
        let raw_rows = json!([
            {"atom":0, "negated":false},
            {"atom":1, "negated":false},
            {"atom":2, "negated":true},
            {"atom":3, "negated":false, "assertion":4},
            {"atom":9, "negated":false}
        ]);
        let conclusion = json!({"atom":3, "negated":false});
        for kind in ["derived_bound", "integer_cut"] {
            let mut rows = raw_rows.clone();
            if kind == "derived_bound" {
                for row in rows.as_array_mut().unwrap() {
                    row["coefficient"] = json!("1/2");
                }
            }
            let mut events = [json!({
                "index":7, "kind":"arithmetic", "data":{
                    "kind":kind, "terms":atoms, "rows":rows, "conclusion":conclusion
                }
            })];
            link_assertions(&goal, &parsed, 5, &mut events);
            let data = &events[0]["data"];
            assert_eq!(data["conclusion"], conclusion);
            let linked = &data["rows"];
            assert_eq!(linked[0]["assertion"], 0);
            assert_eq!(linked[0]["binding"], "normalized");
            assert_eq!(linked[1], rows[1]);
            assert_eq!(linked[2]["assertion"], 3);
            assert_eq!(linked[2]["binding"], "normalized");
            assert_eq!(linked[3], rows[3]);
            assert_eq!(linked[4], rows[4]);
            if kind == "integer_cut" {
                assert!(
                    linked
                        .as_array()
                        .unwrap()
                        .iter()
                        .all(|row| row.get("coefficient").is_none())
                );
            }
        }
    }
}
