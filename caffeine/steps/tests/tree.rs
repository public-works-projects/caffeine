#![forbid(unsafe_code)]

use caffeine_steps::check_source;
use serde_json::{Value, json};

const BRANCHES: &str = include_str!("../../examples/steps/branches.caf");
const R_LINE: &str = "R(a) by finish(a)";
const ATOMS: &str = "predicate P() predicate Q() predicate R() predicate S() predicate T()";

fn at(source: &str, offset: usize) -> Value {
    serde_json::from_str(&check_source(source, offset)).unwrap()
}

fn closing(source: &str) -> Value {
    at(source, source.rfind("close").unwrap())
}

fn rows<'a>(node: &'a Value, key: &str) -> &'a [Value] {
    node[key]
        .as_array()
        .unwrap_or_else(|| panic!("missing {key} array in {node}"))
}

fn find_id(table: &[Value], id: u64) -> &Value {
    table.iter().find(|row| number(&row["id"]) == id).unwrap()
}

fn number(value: &Value) -> u64 {
    value.as_u64().unwrap()
}

fn ids(node: &Value, key: &str) -> Vec<u64> {
    rows(node, key).iter().map(number).collect()
}

fn text<'a>(source: &'a str, span: &Value) -> &'a str {
    let index = |key| usize::try_from(number(&span[key])).unwrap();
    &source[index("start")..index("end")]
}

fn placement<'a>(source: &str, tree: &'a Value, line: &str) -> &'a Value {
    let matching: Vec<_> = rows(tree, "placements")
        .iter()
        .filter(|row| text(source, &row["span"]) == line)
        .collect();
    let [placed] = matching.as_slice() else {
        panic!("expected one placement group for {line}: {tree}");
    };
    placed
}

#[test]
fn sibling_outputs_preserve_separate_paths_witnesses_and_provenance() {
    let reply = closing(BRANCHES);
    assert_eq!(reply["checked"], true, "{reply}");
    let tree = &reply["scope"]["tree"];
    assert_eq!(tree["root"], 0);
    let [root, p, q] = rows(tree, "scopes") else {
        panic!("expected root and two siblings: {tree}");
    };
    assert_eq!(root["id"], 0);
    assert!(root["parent"].is_null() && root["assumption"].is_null());
    let facts = rows(tree, "facts");
    assert!(
        facts
            .windows(2)
            .all(|pair| number(&pair[0]["id"]) < number(&pair[1]["id"]))
    );
    let output = ids(placement(BRANCHES, tree, R_LINE), "facts");
    assert_eq!(output.len(), 2);
    let goals = rows(tree, "goals");
    assert_eq!(goals.len(), 2);
    for (scope, premise) in [(p, "P(a)"), (q, "Q(a)")] {
        assert_eq!(scope["parent"], root["id"]);
        let assumption_id = number(&scope["assumption"]);
        let assumption = find_id(facts, assumption_id);
        assert_eq!(assumption["scope"], scope["id"]);
        assert_eq!(assumption["formula"], premise);
        let result = output
            .iter()
            .map(|&id| find_id(facts, id))
            .find(|row| row["scope"] == scope["id"])
            .unwrap();
        assert_eq!(result["formula"], "R(a)");
        assert_eq!(result["needed"], json!([premise]));
        assert_eq!(result["witnesses"], json!([premise]));
        assert_eq!(result["partners"], json!([[assumption_id]]));
        assert_eq!(result["support"], json!([assumption_id]));
        assert_eq!(result["sources"], json!([assumption_id]));
        let [witness, rule] = rows(result, "inputs") else {
            panic!("expected an assumption and a named rule: {result}");
        };
        assert_eq!(text(BRANCHES, witness), format!("assume {premise}"));
        assert_eq!(rule["kind"], "rule");
        let goal = goals.iter().find(|g| g["scope"] == scope["id"]).unwrap();
        assert_eq!(goal["formula"], "R(a)");
        assert_eq!(goal["met"], true);
        assert_eq!(goal["witnesses"], json!([result["id"]]));
    }
    assert!(rows(&reply["scope"], "facts").is_empty());
    assert!(rows(&reply["scope"], "goals").is_empty());
    assert_eq!(reply["specs"][0]["postulates"], json!(["finish"]));
}

#[test]
fn the_tree_changes_only_at_half_open_source_boundaries() {
    let source = format!("// λ\n{BRANCHES}").replace('\n', "\r\n");
    for (line, before, after) in [("assume P(a)", 1, 2), ("assume Q(a)", 2, 3), (R_LINE, 3, 3)] {
        let end = source.find(line).unwrap() + line.len();
        let incoming = at(&source, end - 1);
        let outgoing = at(&source, end);
        assert_eq!(incoming["checked"], true);
        assert_eq!(rows(&incoming["scope"]["tree"], "scopes").len(), before);
        assert_eq!(rows(&outgoing["scope"]["tree"], "scopes").len(), after);
        if line == R_LINE {
            assert!(
                rows(&incoming["scope"]["tree"], "placements")
                    .iter()
                    .all(|row| text(&source, &row["span"]) != R_LINE)
            );
            assert_eq!(
                ids(
                    placement(&source, &outgoing["scope"]["tree"], R_LINE),
                    "facts"
                )
                .len(),
                2
            );
        }
    }
    let closed = at(&source, source.rfind("close").unwrap() + "close".len());
    assert_eq!(closed["status"], "checked");
    let goals = closed["scope"]["tree"]["goals"].as_array().unwrap();
    assert!(goals.len() == 2 && goals.iter().all(|goal| goal["met"] == true));
    assert_eq!(
        ids(
            placement(&source, &closed["scope"]["tree"], R_LINE),
            "facts"
        )
        .len(),
        2
    );
}

#[test]
fn sibling_facts_cannot_supply_a_joint_premise_or_a_root_goal() {
    let joint = BRANCHES.replace("P(x) or Q(x)", "P(x) and Q(x)");
    let reply = closing(&joint);
    assert_eq!(reply["checked"], false, "{reply}");
    let tree = &reply["scope"]["tree"];
    assert_eq!(rows(tree, "scopes").len(), 3);
    assert!(rows(tree, "facts").iter().all(|f| f["formula"] != "R(a)"));
    assert!(
        rows(tree, "placements")
            .iter()
            .all(|row| text(&joint, &row["span"]) != R_LINE)
    );

    let root = BRANCHES.replace("(Q(a) implies R(a)) }", "(Q(a) implies R(a)) and R(a) }");
    let reply = closing(&root);
    assert_eq!(reply["status"], "open", "{reply}");
    let tree = &reply["scope"]["tree"];
    let goals = rows(tree, "goals");
    assert_eq!(goals.len(), 3);
    assert!(
        goals
            .iter()
            .all(|g| g["met"] == (g["scope"] != tree["root"]))
    );
}

const IMPLICATIONS: &str = "
postulate spec pq { P() implies Q() }
postulate spec qr { Q() implies R() }";

fn direct_or_late(lines: &str) -> String {
    format!(
        "{ATOMS}{IMPLICATIONS}\nspec trial {{ (P() implies Q()) and (P() implies R()) }}
proof trial {{
{lines}
    R() by qr()
    close
}}"
    )
}

#[test]
fn a_directly_met_goal_still_opens_and_its_consequent_is_a_fact() {
    let source = direct_or_late("    P() implies Q() by pq()\n    assume P()");
    let before = at(&source, source.find("assume P()").unwrap());
    let goals = rows(&before["scope"]["tree"], "goals");
    assert_eq!(goals.len(), 2);
    assert_eq!(goals[0]["formula"], "P implies Q");
    assert_eq!(goals[0]["met"], true);
    assert_opened_consequent(&source);
}

#[test]
fn a_late_implication_opens_in_the_existing_child_at_its_own_prefix() {
    let source = direct_or_late("    assume P()\n    P() implies Q() by pq()");
    let before = at(&source, source.find("P() implies Q() by pq()").unwrap());
    let tree = &before["scope"]["tree"];
    assert!(rows(tree, "facts").iter().all(|f| f["formula"] != "Q"));
    assert!(rows(tree, "goals").iter().all(|g| g["met"] == false));
    assert_opened_consequent(&source);
    let too_early = source.replace(
        "    P() implies Q() by pq()\n    R() by qr()",
        "    R() by qr()\n    P() implies Q() by pq()",
    );
    assert_eq!(closing(&too_early)["checked"], false);
}

fn assert_opened_consequent(source: &str) {
    let reply = closing(source);
    assert_eq!(reply["checked"], true, "{reply}");
    let tree = &reply["scope"]["tree"];
    let [_, child] = rows(tree, "scopes") else {
        panic!("both matching goals share one opening: {tree}");
    };
    let facts = rows(tree, "facts");
    let q = facts.iter().find(|f| f["formula"] == "Q").unwrap();
    assert_eq!(q["scope"], child["id"]);
    assert_eq!(q["reason_kind"], "opened");
    assert_eq!(q["support"], json!([child["assumption"]]));
    let [inst] = ids(placement(source, tree, "P() implies Q() by pq()"), "facts")[..] else {
        panic!("one authored implication expected");
    };
    let inputs = ids(q, "sources");
    assert_eq!(inputs.len(), 2);
    assert!(inputs.contains(&inst) && inputs.contains(&number(&child["assumption"])));
    assert_eq!(rows(tree, "goals").len(), 2);
    assert!(rows(tree, "goals").iter().all(|g| g["met"] == true));
}

#[test]
fn a_repeated_opening_advances_an_implication_chain_once_per_edge() {
    let source = format!(
        "{ATOMS}\npostulate spec chain {{ P() implies (P() implies R()) }}
spec trial {{ P() implies (P() implies R()) }}
proof trial {{
    P() implies (P() implies R()) by chain()
    assume P()
    assume P()
    close
}}"
    );
    let before_second = at(&source, source.rfind("assume P()").unwrap());
    let tree = &before_second["scope"]["tree"];
    assert!(rows(tree, "facts").iter().all(|f| f["formula"] != "R"));
    assert_eq!(rows(tree, "goals")[0]["formula"], "P implies R");
    let reply = closing(&source);
    assert_eq!(reply["checked"], true, "{reply}");
    let tree = &reply["scope"]["tree"];
    let [root, first, second] = rows(tree, "scopes") else {
        panic!("expected a chain of two openings: {tree}");
    };
    assert_eq!(first["parent"], root["id"]);
    assert_eq!(second["parent"], first["id"]);
    assert_ne!(first["assumption"], second["assumption"]);
    let r = rows(tree, "facts")
        .iter()
        .find(|f| f["formula"] == "R")
        .unwrap();
    assert_eq!(r["scope"], second["id"]);
    assert_eq!(r["reason_kind"], "opened");
    assert_eq!(
        r["support"],
        json!([first["assumption"], second["assumption"]])
    );
}

#[test]
fn one_opening_can_create_separate_children_at_two_parents() {
    let source = format!(
        "{ATOMS}\npostulate spec finish {{ ((P() or Q()) and S()) implies (R() and T()) }}
spec trial {{ (P() implies (S() implies (R() and T()))) and (Q() implies (S() implies (R() and T()))) }}
proof trial {{
    assume P()
    assume Q()
    assume S()
    R() and T() by finish()
    close
}}"
    );
    let reply = closing(&source);
    assert_eq!(reply["checked"], true, "{reply}");
    let tree = &reply["scope"]["tree"];
    let [root, p, q, s_p, s_q] = rows(tree, "scopes") else {
        panic!("expected two levels under the root: {tree}");
    };
    for (child, parent) in [(s_p, p), (s_q, q)] {
        assert_eq!(parent["parent"], root["id"]);
        assert_eq!(child["parent"], parent["id"]);
        let fact = find_id(rows(tree, "facts"), number(&child["assumption"]));
        assert_eq!(fact["formula"], "S");
        assert_eq!(fact["scope"], child["id"]);
    }
    let facts = rows(tree, "facts");
    let outputs = ids(placement(&source, tree, "R() and T() by finish()"), "facts");
    assert_eq!(outputs.len(), 2);
    for (id, scope) in outputs.into_iter().zip([s_p, s_q]) {
        let whole = find_id(facts, id);
        assert_eq!(whole["formula"], "R and T");
        assert_eq!(whole["scope"], scope["id"]);
        for component in ["R", "T"] {
            assert!(facts.iter().any(|fact| fact["formula"] == component
                && fact["scope"] == scope["id"]
                && fact["reason_kind"] == "conjunct"
                && fact["sources"] == json!([id])));
        }
    }
}

#[test]
fn an_imported_implication_licenses_a_child_but_not_a_root_conclusion() {
    let source = format!(
        "{ATOMS}{IMPLICATIONS}\nspec trial {{ R() }}
proof trial {{
    P() implies Q() by pq()
    assume P()
    R() by qr()
    close
}}"
    );
    let reply = at(
        &source,
        source.find("assume P()").unwrap() + "assume P()".len(),
    );
    assert_eq!(reply["checked"], false);
    let tree = &reply["scope"]["tree"];
    assert_eq!(reply["status"], "open");
    assert_eq!(rows(tree, "scopes").len(), 2);
    let q = rows(tree, "facts")
        .iter()
        .find(|f| f["formula"] == "Q")
        .unwrap();
    assert_eq!(q["scope"], 1);
    assert_eq!(q["implication"], 0);
    assert_eq!(q["assumption"], 1);
    let bare = source.replace("P() implies Q() by pq()", "");
    assert_eq!(closing(&bare)["status"], "invalid");
}

#[test]
fn a_met_child_does_not_publish_its_discharged_implication() {
    let source = format!(
        "{ATOMS}\npostulate spec pr {{ P() implies R() }}\npostulate spec seed {{ P() }}
spec trial {{ (P() implies R()) and R() }}
proof trial {{
    assume P()
    R() by pr()
    P() by seed()
    R() by P() implies R()
    close
}}"
    );
    let reply = closing(&source);
    assert_eq!(reply["checked"], true, "{reply}");
    let missing = source.replace("R() by pr()", "");
    assert_eq!(closing(&missing)["status"], "open");
    assert!(
        rows(&reply["scope"]["tree"], "facts")
            .iter()
            .all(|f| f["formula"] != "P implies R")
    );
    let explicit = source.replace(
        "    P() by seed()",
        "    P() by seed()\n    P() implies R() by pr()",
    );
    assert_eq!(closing(&explicit)["checked"], true);
}

#[test]
fn mixed_alternatives_have_to_use_complete_inputs_on_the_same_path() {
    let source = format!(
        "{ATOMS}\npostulate spec supplyS {{ Q() implies S() }}
postulate spec supplyT {{ P() implies T() }}
postulate spec finish {{ ((P() and S()) or (Q() and T())) implies R() }}
spec trial {{ (P() implies R()) and (Q() implies R()) }}
proof trial {{
    assume P()
    assume Q()
    S() by supplyS()
    T() by supplyT()
    R() by finish()
    close
}}"
    );
    assert_eq!(closing(&source)["checked"], false);
    let on_paths = source.replace(
        "(P() and S()) or (Q() and T())",
        "(P() and T()) or (Q() and S())",
    );
    let reply = closing(&on_paths);
    assert_eq!(reply["checked"], true, "{reply}");
    let tree = &reply["scope"]["tree"];
    assert_eq!(
        ids(placement(&on_paths, tree, "R() by finish()"), "facts").len(),
        2
    );
}
