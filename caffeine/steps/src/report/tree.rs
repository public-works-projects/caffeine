//! R-POINT-01 and R-STEPS-10/16. Preview only committed nodes at the
//! requested byte boundary. The flat projection follows a common path;
//! the tree keeps each placement and its original input occurrences.
use super::occurrences::Occurrences;
use super::{parameters, range};
use crate::Span;
use crate::program::Program;
use crate::replay::{Block, Fact, Note, Origin, Proof};
use crate::syntax::{Formula, Spec};
use serde_json::{Value, json};

// Work for one display-only test of all shown rows.
const GRAY: usize = 262_144;

struct Prefix {
    facts: usize,
    public: super::occurrences::Occurrences,
    scopes: usize,
    goals: Vec<usize>,
    common: usize,
    arm: Option<usize>,
}

impl Prefix {
    fn new(proof: &Proof, offset: usize) -> Self {
        let facts = proof.facts.partition_point(|f| f.span.end <= offset);
        let scopes = 1 + proof.scopes[1..].partition_point(|s| s.span.end <= offset);
        let goals: Vec<_> = proof
            .goals
            .iter()
            .enumerate()
            .filter(|(_, g)| g.scope < scopes && g.opened.is_none_or(|child| child >= scopes))
            .map(|(id, _)| id)
            .collect();
        let common = goals
            .iter()
            .map(|&id| proof.goals[id].scope)
            .reduce(|a, b| common_ancestor(proof, a, b))
            .unwrap_or(0);
        let arm = (1..scopes).rev().find(|&id| {
            proof.scopes[id]
                .arm
                .as_ref()
                .is_some_and(|a| a.end.is_none() || offset < a.body_span.end)
        });
        Self {
            public: super::occurrences::Occurrences::new(proof, facts),
            arm,
            facts,
            scopes,
            goals,
            common,
        }
    }

    fn path(&self, proof: &Proof) -> Vec<bool> {
        let mut path = vec![false; self.scopes];
        let mut scope = Some(self.arm.unwrap_or(self.common));
        while let Some(id) = scope {
            path[id] = true;
            scope = proof.scopes[id].parent;
        }
        path
    }
}

fn common_ancestor(proof: &Proof, mut a: usize, mut b: usize) -> usize {
    while a != b {
        // Scope IDs increase along a path. The larger ID cannot be
        // an ancestor of the smaller, so move it toward the root.
        let later = if a > b { &mut a } else { &mut b };
        *later = proof.scopes[*later].parent.expect("nonroot scope");
    }
    a
}

pub(super) fn scope(
    program: &Program,
    proof: &Proof,
    spec: &Spec,
    offset: usize,
    closed: bool,
) -> Value {
    let prefix = Prefix::new(proof, offset);
    let rows = Facts::render(program, proof, &prefix);
    // `close` leaves nothing open, but its goals still say what met them.
    let (goals, tree_goals) = goals(proof, &prefix, spec);
    let (goal, goal_span) = match (closed, prefix.common) {
        (true, _) => (None, None),
        (false, 0) => (
            Some(spec.statement.to_string()),
            Some(range(&spec.statement_span)),
        ),
        (false, _) => (
            Some(spec.goal().to_string()),
            Some(range(&spec.conclusion_span)),
        ),
    };
    let mut result = json!({
        "spec": proof.name, "span": range(&proof.span), "parameters": parameters(spec),
        "spec_span": range(&spec.span), "statement_span": range(&spec.statement_span),
        "goal": goal, "goal_span": goal_span,
    });
    result["allows"] = Value::Array(
        proof
            .offers
            .at(offset)
            .map(|(name, span)| json!({"name": name, "span": range(&span)}))
            .collect(),
    );
    result["facts"] = Value::Array(rows.facts);
    result["conjunctions"] = Value::Array(rows.conjunctions);
    result["goals"] = Value::Array(goals);

    let mut tree = json!({"root": 0});
    tree["scopes"] = Value::Array(scopes(proof, &prefix));
    tree["blocks"] = Value::Array(blocks(proof, &prefix, offset));
    tree["facts"] = Value::Array(rows.tree);
    tree["placements"] = Value::Array(rows.placements.into_iter().map(Placement::row).collect());
    tree["goals"] = Value::Array(tree_goals);
    if !proof.awaited.is_empty() {
        tree["terminates"] = awaited(proof, offset);
    }
    result["tree"] = tree;
    result
}

// What each `terminates` shows. Its branch must end before it can be told.
fn awaited(proof: &Proof, offset: usize) -> Value {
    let above = proof.awaited.iter().filter(|one| one.span.end <= offset);
    let row = |one: &crate::replay::Awaited| {
        let message = one.answer.as_ref().and_then(|answer| answer.as_ref().err());
        json!({"use": one.call.to_string(), "span": range(&one.span),
            "met": matches!(one.answer, Some(Ok(()))), "message": message})
    };
    above.map(row).collect()
}

// The blocks begun before the cursor, also one that has no branch yet.
fn blocks(proof: &Proof, prefix: &Prefix, offset: usize) -> Vec<Value> {
    let begun = proof.blocks.iter().filter(|block| block.start < offset);
    let row = |block: &Block| {
        let arms = block.branches.iter().filter(|&&id| id < prefix.scopes);
        let arms = arms.map(|&id| {
            let arm = proof.scopes[id].arm.as_ref().expect("a branch");
            let span = range(&arm.heading_span);
            json!({"scope": id, "heading": arm.heading, "heading_span": span})
        });
        let finished = block.end.is_some_and(|end| end <= offset);
        let mut row = json!({
            "block_id": block.start, "form": block.form, "finished": finished,
            "arms": arms.collect::<Vec<_>>(), "lifted": [], "note": null,
        });
        if finished {
            row["lifted"] = json!(prefix.public.list(&block.lifted));
            row["note"] = block.note.as_ref().map_or(Value::Null, note);
        }
        row
    };
    begun.map(row).collect()
}

// The evidence of a lifted row, by branch.
fn branches(proof: &Proof, public: &Occurrences, fact: &Fact, block: &Block) -> Value {
    let Origin::Selected { partners, .. } = &fact.origin else {
        unreachable!("a lifted row is selected");
    };
    let branches = block.branches.iter().zip(partners).map(|(&id, group)| {
        let arm = proof.scopes[id].arm.as_ref().expect("a branch");
        let rows = public.witnesses(proof, &crate::replay::ids(group));
        json!({"scope": id, "heading": arm.heading, "rows": rows})
    });
    branches.collect()
}

fn note(note: &Note) -> Value {
    let (code, severity, message) = match note {
        Note::Missing(message) => ("not_covered", "info", message.as_str()),
        Note::Unknown(message) => ("lift_limit", "info", message.as_str()),
        Note::Idle => (
            "vacuous_cover",
            "warning",
            "Every branch only repeats what was known before the block.",
        ),
    };
    json!({"code": code, "severity": severity, "message": message})
}

fn scopes(proof: &Proof, prefix: &Prefix) -> Vec<Value> {
    let mut budget = GRAY;
    let mut gray = vec![true; prefix.scopes];
    for fact in &proof.facts[..prefix.facts] {
        let id = fact.scope;
        if !fact.conditional()
            && gray[id]
            && !matches!(fact.origin, Origin::Assume)
            && let Some(arm) = &proof.scopes[id].arm
        {
            let guards = arm
                .guards
                .iter()
                .map(|&a| &proof.facts[a].formula)
                .collect::<Vec<_>>();
            gray[id] =
                crate::core::Core::follows(&proof.forms, &guards, &fact.formula, &mut budget)
                    .unwrap_or(false);
        }
    }
    proof.scopes[..prefix.scopes]
        .iter()
        .enumerate()
        .map(|(id, scope)| {
            if let Some(arm) = &scope.arm {
                return json!({
                    "id":id, "parent":scope.parent,"assumption":scope.assumption.map(|i| prefix.public.id(i)),"span":range(&scope.span),"folded":false,
                    "kind":"arm","form":proof.blocks[arm.block].form,
                    "block_id":proof.blocks[arm.block].start,"heading":arm.heading,
                    "heading_span":range(&arm.heading_span),"body_span":range(&arm.body_span),
                    "assumptions":prefix.public.list(&arm.guards),
                    "supposition":proof.path(id).to_string(),"gray":gray[id]
                });
            }
            json!({
                "id": id, "parent": scope.parent, "assumption": scope.assumption.map(|i| prefix.public.id(i)),
                "span": range(&scope.span), "folded": false,
            })
        })
        .collect()
}

#[derive(Default)]
struct Facts {
    facts: Vec<Value>,
    conjunctions: Vec<Value>,
    tree: Vec<Value>,
    placements: Vec<Placement>,
}

struct Placement {
    span: Span,
    facts: Vec<usize>,
}

impl Placement {
    fn row(self) -> Value {
        json!({"span": range(&self.span), "facts": self.facts})
    }
}

impl Facts {
    fn render(program: &Program, proof: &Proof, prefix: &Prefix) -> Self {
        let mut rows = Self::default();
        let path = prefix.path(proof);
        let mut work = 1_048_576;
        let mut core = None;
        let mut automatic = Vec::with_capacity(prefix.facts);
        let mut budget = GRAY;
        for (id, fact) in proof.facts[..prefix.facts].iter().enumerate() {
            let opened = match &fact.origin {
                Origin::Opened { .. } => true,
                Origin::Part { source, .. } => automatic[*source],
                _ => false,
            };
            automatic.push(opened);
            if fact.conditional() {
                continue;
            }
            let public = &prefix.public;
            let row_id = public.id(id);
            let mut row = program.fact(proof, fact);
            if matches!(
                fact.origin,
                Origin::Selected {
                    reading: "unpack",
                    ..
                }
            ) {
                row["gray"] = Value::Bool(
                    crate::core::Core::follows(&proof.forms, &[], &fact.formula, &mut budget)
                        .unwrap_or(false),
                );
            }
            if let Some(reason) = &fact.reason_span {
                row["reason_span"] = range(reason);
            }
            if path[fact.scope] && !opened {
                let table = if matches!(fact.formula, Formula::And(_)) {
                    &mut rows.conjunctions
                } else {
                    &mut rows.facts
                };
                table.push(row.clone());
            }
            if !matches!(fact.origin, Origin::Opened { .. } | Origin::Part { .. }) {
                rows.place(&fact.span, row_id);
            }
            if let Origin::Opened {
                source, assumption, ..
            } = fact.origin
            {
                // Keep earlier evidence addressable. Only a direct opening
                // represents the parent fact without extra assumptions.
                let base = proof.facts[source].scope;
                if !proof.facts[source].conditional()
                    && !matches!(proof.facts[source].formula, Formula::Iff(..))
                    && (base == fact.scope || proof.scopes[fact.scope].parent == Some(base))
                {
                    let folded = &mut rows.tree[public.id(source)]["folded_into"];
                    if folded.is_null() {
                        *folded = json!([]);
                    }
                    folded.as_array_mut().unwrap().push(json!(row_id));
                }
                if !proof.facts[source].conditional() {
                    row["implication"] = Value::from(public.id(source));
                }
                row["assumption"] = Value::from(public.id(assumption));
            }
            super::fact::evidence(&mut row, fact, public, proof);
            row["id"] = Value::from(row_id);
            row["scope"] = Value::from(fact.scope);
            row["support"] = json!(public.list(&fact.support));
            row["bindings"] = json!(public.pairs(&fact.bindings));
            let sources = fact.shown_sources();
            public.evidence(proof, &mut row, &sources, &fact.discharged);
            if let Some(block) = proof.blocks.iter().find(|block| block.lifted.contains(&id)) {
                row["branches"] = branches(proof, public, fact, block);
            }
            row["sources"] = json!(public.witnesses(proof, &sources));
            if proof.scopes[fact.scope].frame != 0 {
                let frame = proof.scopes[fact.scope].frame;
                let arm = proof.scopes[frame].arm.as_ref().unwrap();
                let end = arm.end.unwrap_or(prefix.facts).min(prefix.facts);
                let can = prefix.arm == Some(frame) && {
                    let core = core.get_or_insert_with(|| proof.core_shown(end));
                    proof
                        .destination(core, id, end, &mut work)
                        .flatten()
                        .is_some()
                };
                row["can_unrestrict"] = Value::Bool(can);
            }
            rows.tree.push(row);
        }
        rows
    }

    fn place(&mut self, span: &Span, id: usize) {
        if let Some(last) = self.placements.last_mut()
            && last.span == *span
        {
            last.facts.push(id);
        } else {
            self.placements.push(Placement {
                span: span.clone(),
                facts: vec![id],
            });
        }
    }
}

fn goals(proof: &Proof, prefix: &Prefix, spec: &Spec) -> (Vec<Value>, Vec<Value>) {
    let mut work = 1_048_576;
    let mut flat = Vec::new();
    let mut tree = Vec::new();
    let mut core = None;
    for &id in &prefix.goals {
        let goal = &proof.goals[id];
        let wanted = (goal.scope, &goal.formula);
        let core = core.get_or_insert_with(|| proof.core_shown(prefix.facts));
        let usage = proof.goal_support(core, wanted, prefix.facts, &mut work);
        let mut limited = usage.is_err();
        let mut used = usage.unwrap_or_default();
        let bindings = used
            .as_ref()
            .and_then(|ids| proof.bindings(goal.scope, ids, &mut work));
        if used.is_some() && bindings.is_none() {
            limited = true;
            used = None;
        }
        let bindings = bindings.unwrap_or_default();
        let met = used.is_some();
        let witnesses = crate::replay::ids(&used.unwrap_or_default());
        let formula = goal.formula.to_string();
        if goal.scope == prefix.common {
            let rows = witnesses
                .iter()
                .map(|&i| {
                    let fact = &proof.facts[i];
                    json!({"formula": fact.formula.to_string(), "span": range(&fact.span)})
                })
                .collect::<Vec<_>>();
            flat.push(json!({"formula": formula, "met": met, "witnesses": rows}));
        }
        let public = &prefix.public;
        let mut row = json!({
            "id": id, "scope": goal.scope, "formula": formula, "met": met, "witnesses": public.witnesses(proof,&witnesses),
            "bindings":public.pairs(&bindings.changed),"support":public.list(&bindings.support),
            "limited":limited,"span":range(if goal.scope==0 {&spec.statement_span} else {&spec.conclusion_span}),
        });
        public.evidence(proof, &mut row, &witnesses, &bindings.discharged);
        tree.push(row);
    }
    (flat, tree)
}
