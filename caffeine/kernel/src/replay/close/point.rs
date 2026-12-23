//! Read-only inspection of a prefix of the same replay used by checking.
//! [NielsonEtAl1999] F. Nielson, H. R. Nielson and C. Hankin, Principles
//! of Program Analysis, §§1.2–1.3, pp. 3–5. Use block entry and exit
//! points for exact proof prefixes. No data-flow join across siblings.
mod guarded;
mod prefix;
use super::{Context, Evidence, Leaf, Open, Outcome, Replay, Term};
use crate::groups::Group;
use crate::obligation::VisibleDecrease;
use crate::replay::{prepare, prepare_group};
use crate::syntax::{Decl, DeclKind, Error, Pos, Proof, ProofKind};
use crate::{FactOrigin, Names, ProgramPoint, ProofScope, Result, Theory, VisibleFact};
use prefix::prefix;

pub(crate) fn scope_at(
    theory: &Theory,
    decl: &Decl,
    group: Option<&Group<'_>>,
    point: ProgramPoint<'_>,
) -> Result<ProofScope> {
    let (prepared, proof) = if let Some(group) = group {
        prepare_group(theory, decl, group)?
    } else {
        let DeclKind::Theorem {
            params,
            requires,
            goal,
            proof,
        } = &decl.kind
        else {
            return Err(decl.pos.error("expected a spec with a proof"));
        };
        (prepare(theory, decl, params, requires, goal)?, proof)
    };
    let mut cx = prepared.cx;
    let mut target = prepared.goal;
    let mut block = proof.body();
    if matches!(block.kind, ProofKind::Guarded { .. }) {
        let reserved = cx.reserved_names(&decl.name);
        return guarded::at(&cx, block, &target, &reserved, point);
    }
    let mut path = Vec::new();
    for &index in point.path {
        let (child, case, goal) = cx.arm_at(block, &target, index)?;
        path.push(case.constructor.clone());
        cx = child;
        target = goal;
        block = &case.proof;
    }
    let reserved = cx.reserved_names(&decl.name);
    inspect_block(&cx, block, &target, path, &reserved, point)
}

fn inspect_block(
    cx: &Context<'_>,
    block: &Proof,
    target: &Term,
    path: Vec<String>,
    reserved: &Names,
    point: ProgramPoint<'_>,
) -> Result<ProofScope> {
    let mut scope = initial(cx, target, path, reserved);
    match &block.kind {
        ProofKind::Close { lines, complete } if !point.after_split => {
            if point.lines > lines.len()
                || point.closed && (!complete || point.lines != lines.len())
            {
                return Err(block.pos.error("invalid proof boundary"));
            }
            let replay = Replay::new(cx, target, lines);
            prefix(
                &mut scope,
                replay,
                target,
                lines,
                point.lines,
                point.closed.then_some(block.pos),
                reserved,
            );
        }
        ProofKind::Match { close, .. } | ProofKind::Induction { close, .. }
            if point.lines == 0 && (!point.closed || point.after_split && *close) =>
        {
            if point.after_split {
                let outer = if point.closed {
                    Outer::Passed
                } else if *close {
                    Outer::Pending
                } else {
                    Outer::Absent
                };
                after_split(cx, block, target, reserved, &mut scope, outer);
            }
        }
        _ => return Err(block.pos.error("invalid proof boundary")),
    }
    Ok(scope)
}

fn initial(cx: &Context<'_>, goal: &Term, path: Vec<String>, reserved: &Names) -> ProofScope {
    let mut facts = Vec::new();
    let premise = cx
        .premise_order
        .iter()
        .collect::<std::collections::BTreeSet<_>>();
    for name in cx
        .premise_order
        .iter()
        .chain(cx.proofs.keys().filter(|n| !premise.contains(n)))
    {
        facts.push(VisibleFact {
            kind: if premise.contains(name) {
                "premise"
            } else {
                "induction"
            },
            label: Some(name.clone()),
            text: cx.proofs[name].display_in(reserved).to_string(),
            local_to_goal: false,
            origin: if premise.contains(name) {
                FactOrigin::Premise
            } else {
                FactOrigin::Induction
            },
            licensed_by: None,
        });
    }
    ProofScope {
        path,
        bindings: cx.locals.clone(),
        check: None,
        facts,
        goals: vec![goal.display_in(reserved).to_string()],
        decreases: Vec::new(),
        error: None,
        error_pos: None,
    }
}

fn append(scope: &mut ProofScope, reserved: &Names, index: usize, event: Evidence<'_>) {
    let mut push = |kind, label, value: &Term, local_to_goal, licensed_by| {
        scope.facts.push(VisibleFact {
            kind,
            label,
            text: value.display_in(reserved).to_string(),
            local_to_goal,
            origin: FactOrigin::Line(index),
            licensed_by,
        });
    };
    match event {
        Evidence::Statement(_, claim) => {
            scope
                .facts
                .retain(|fact| !fact.local_to_goal || matches!(fact.origin, FactOrigin::Prefix(_)));
            scope.facts.push(VisibleFact {
                kind: "statement",
                label: None,
                text: claim.display_in(reserved).to_string(),
                local_to_goal: false,
                origin: FactOrigin::Line(index),
                licensed_by: None,
            });
        }
        Evidence::Arithmetic(step, term, private) => {
            push("arithmetic", Some(step.name.clone()), term, private, None);
        }
        Evidence::Application(item, instance, locals) => {
            // Replay publishes the event only after the entire use succeeds.
            for name in &item.witnesses {
                scope.bindings.insert(name.clone(), locals[name].clone());
            }
            for fact in &instance.facts {
                push("use", None, fact, false, instance.licensed_by);
            }
        }
    }
}

impl ProofScope {
    fn add_decrease(&mut self, open: &mut Open, arm: Option<&str>) {
        if let Some((pos, _, text)) = open.decrease.take() {
            self.decreases.push(VisibleDecrease {
                text,
                pos,
                arm: arm.map(str::to_owned),
            });
        }
    }

    fn fail(&mut self, error: Error) {
        self.error = Some(error.message);
        self.error_pos = Some(error.pos);
    }
}

enum Outer {
    Absent,
    Pending,
    Passed,
}

// Outside the split, no sibling's local facts escape. Include every
// outstanding arm, even if one earlier arm had a malformed proof line.
fn after_split(
    cx: &Context<'_>,
    block: &Proof,
    target: &Term,
    reserved: &Names,
    scope: &mut ProofScope,
    outer: Outer,
) {
    let mut goals = Vec::new();
    let result = cx.induction_cases(block, target, &mut Vec::new(), |branch, case, goal, _| {
        let leaf = Leaf::new(
            &case.proof,
            matches!(outer, Outer::Passed).then_some(case.pos),
        )?;
        let name = &case.constructor;
        let pos = leaf.pos;
        let outcome = inspect_arm(branch, leaf, goal, matches!(outer, Outer::Pending));
        note_arm(scope, &mut goals, name, goal, reserved, pos, outcome);
        Ok(())
    });
    match result {
        Ok(()) => scope.goals = goals,
        Err(e) => scope.fail(e),
    }
}

// Keep the first failing transition together with its arm and position
// while retaining every outstanding sibling goal in source order.
fn note_arm(
    scope: &mut ProofScope,
    goals: &mut Vec<String>,
    name: &str,
    goal: &Term,
    reserved: &Names,
    pos: Pos,
    outcome: Result<Option<Outcome>>,
) {
    let error = match outcome {
        Ok(Some(Outcome::Checked(_))) => return,
        Ok(Some(Outcome::Open(mut open))) => {
            let pos = open.stopped_at().unwrap_or(pos);
            scope.add_decrease(&mut open, Some(name));
            if let Some((_, _, Some(claim))) = open.checkpoint {
                goals.push(format!("{name}: close {}", claim.display_in(reserved)));
            }
            Some(pos.error(open.message))
        }
        Ok(None) => None,
        Err(error) => Some(error),
    };
    goals.push(format!("{name}: {}", goal.display_in(reserved)));
    if scope.error.is_none()
        && let Some(error) = error
    {
        scope.fail(error.pos.error(format!("{name}: {}", error.message)));
    }
}

// Between the split and its close, validate each prefix but leave
// its result pending unless this arm already checked it locally.
fn inspect_arm(
    cx: &Context<'_>,
    leaf: Leaf<'_>,
    goal: &Term,
    awaiting_close: bool,
) -> Result<Option<Outcome>> {
    if leaf.complete || !awaiting_close {
        return cx.close_outcome(leaf, goal).map(Some);
    }
    let mut replay = Replay::new(cx, goal, leaf.lines);
    Ok(replay
        .run(leaf.lines, |_| {})?
        .map(|open| cx.explained(open)))
}
