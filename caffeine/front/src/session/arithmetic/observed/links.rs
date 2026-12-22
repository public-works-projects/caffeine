//! Inspection only. A unique normalized match identifies an equivalent query
//! row, not a record of which premises the solver used during preprocessing.
use super::{Row, as_row, decode, terms};
use caffeine_kernel::Obligation;
use serde_json::{Value, json};

pub(in crate::session) fn link_assertions(
    goal: &Obligation,
    parsed: &str,
    count: usize,
    events: &mut [Value],
) {
    let mut conflicts = events
        .iter_mut()
        .filter(|event| event["kind"] == "arithmetic" && event["data"]["kind"] == "linear_conflict")
        .take(16)
        .peekable();
    if conflicts.peek().is_none() || count > 256 || parsed.len() > 256 * 1024 {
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
    for event in conflicts {
        let data = &mut event["data"];
        let (Some(terms), Some(records)) = (data["terms"].as_array(), data["rows"].as_array())
        else {
            continue;
        };
        if records.len() > 24 {
            continue;
        }
        let links: Vec<_> = records
            .iter()
            .enumerate()
            .filter_map(|(i, record)| {
                if record.get("assertion").is_some() {
                    return None;
                }
                let row = decode(goal, terms, record)?;
                Some((i, unique(&assertions, &row)?))
            })
            .collect();
        for (i, index) in links {
            data["rows"][i]["assertion"] = json!(index);
            data["rows"][i]["binding"] = json!("normalized");
        }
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

fn unique(assertions: &[Option<Row>], row: &Row) -> Option<usize> {
    let mut matches = assertions
        .iter()
        .enumerate()
        .filter(|(_, candidate)| candidate.as_ref() == Some(row));
    let (index, _) = matches.next()?;
    matches.next().is_none().then_some(index)
}
