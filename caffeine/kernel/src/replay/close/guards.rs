//! R-TERM-04 TERM-SPLIT, Scope.lean Replay.split. Resolve the guard
//! after a successful common prefix and derive both polarities here.
//! Neither a source position nor a caller-supplied assumption selects
//! the proof obligation. Even an omitted else has a negative obligation.
use super::{Context, Evidence, Instance, Leaf, Open, Replay, Result, Term};
use crate::syntax::{ArithmeticStep, BranchTest, GuardArm, Proof, ProofKind, ProofLine, Use};

pub(super) struct Start<'p> {
    replay: Replay<'p, 'p>,
    history: Vec<Prior<'p>>,
    failure: Option<Open>,
}

// Inspection needs the source products of earlier lines as well as the
// state they established. Never reapply a use to obtain those products.
#[derive(Clone)]
enum Prior<'p> {
    Application(&'p Use, Instance),
    Arithmetic(&'p ArithmeticStep, Term, bool),
    Statement(usize, Term),
}

impl<'p> Start<'p> {
    pub(super) fn claims(&self) -> usize {
        self.history
            .iter()
            .filter(|row| matches!(row, Prior::Statement(..)))
            .count()
    }

    pub(super) fn enter(
        self,
        observe: &mut impl FnMut(Evidence<'_>),
    ) -> std::result::Result<Replay<'p, 'p>, Open> {
        for prior in &self.history {
            observe(match prior {
                Prior::Application(item, instance) => {
                    Evidence::Application(item, instance, &self.replay.scope.locals)
                }
                Prior::Arithmetic(step, term, private) => {
                    Evidence::Arithmetic(step, term, *private)
                }
                Prior::Statement(index, term) => Evidence::Statement(*index, term),
            });
        }
        match self.failure {
            Some(open) => Err(open),
            None => Ok(self.replay),
        }
    }

    fn prefix(cx: &Context<'p>, goal: &Term, lines: &'p [ProofLine]) -> Result<Self> {
        let mut replay = Replay::new(cx, goal, lines);
        let mut history = Vec::new();
        let mut failure = None;
        for line in lines {
            let mut record = |event: Evidence<'_>| {
                history.push(match (line, event) {
                    (ProofLine::Use(item), Evidence::Application(_, instance, _)) => {
                        Prior::Application(item, instance.clone())
                    }
                    (ProofLine::Arithmetic(step), Evidence::Arithmetic(_, term, private)) => {
                        Prior::Arithmetic(step, term.clone(), private)
                    }
                    (ProofLine::Check { .. }, Evidence::Statement(index, term)) => {
                        Prior::Statement(index, term.clone())
                    }
                    _ => unreachable!("evidence belongs to its source line"),
                });
            };
            failure = replay.advance(line, &mut record)?;
            if failure.is_some() {
                break;
            }
        }
        Ok(Self {
            replay,
            history,
            failure,
        })
    }
}

pub(super) struct Arm<'p> {
    pub name: String,
    pub source: &'p GuardArm,
    pub guards: Vec<Term>,
}

pub(super) fn resolve<'p>(cx: &Context<'_>, proof: &'p Proof) -> Result<Vec<Arm<'p>>> {
    let ProofKind::Guarded { test, arms, .. } = &proof.kind else {
        return Err(proof.pos.error("expected a statement split"));
    };
    match test {
        BranchTest::If(expr) => {
            let [yes, no] = arms.as_slice() else {
                return Err(proof
                    .pos
                    .error("if requires both the positive and negative case"));
            };
            let condition = cx.theory.formula(expr, &cx.locals, proof.pos)?;
            condition.require_size(1, proof.pos)?;
            Ok(vec![
                Arm {
                    name: "if".into(),
                    source: yes,
                    guards: vec![condition.clone()],
                },
                Arm {
                    name: "else".into(),
                    source: no,
                    guards: vec![Term::negate(condition)],
                },
            ])
        }
    }
}

impl Context<'_> {
    pub(in crate::replay) fn guard_cases(
        &self,
        proof: &Proof,
        goal: &Term,
        log: &mut Vec<String>,
        mut visit: impl FnMut(
            &Context<'_>,
            Option<&str>,
            Leaf<'_>,
            &Term,
            &mut Vec<String>,
        ) -> Result<()>,
    ) -> Result<()> {
        let ProofKind::Guarded { prefix, close, .. } = &proof.kind else {
            return Err(proof.pos.error("expected a statement split"));
        };
        let start = Start::prefix(self, goal, prefix)?;
        if start.failure.is_some() {
            let leaf = Leaf {
                pos: proof.pos,
                lines: &[],
                complete: false,
                start: Some(Box::new(start)),
            };
            return visit(self, None, leaf, goal, log);
        }
        let arms = resolve(&start.replay.scope, proof)?;
        for arm in arms {
            let source = arm.source;
            let mut leaf = Leaf::new(&source.proof, close.then_some(source.pos))?;
            let replay = start
                .replay
                .branch(leaf.lines, &arm.name, &arm.guards, source.pos)?;
            let context = replay.scope.clone();
            leaf.start = Some(Box::new(Start {
                replay,
                history: start.history.clone(),
                failure: None,
            }));
            let mut branch = arm
                .guards
                .iter()
                .map(|fact| format!("assume {fact}"))
                .collect();
            visit(&context, Some(&arm.name), leaf, goal, &mut branch).map_err(|mut e| {
                e.message = format!("case {}: {}", arm.name, e.message);
                e
            })?;
            log.push(format!("case {}", arm.name));
            log.extend(branch.into_iter().map(|line| format!("  {line}")));
        }
        Ok(())
    }
}
