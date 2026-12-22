//! R-TERM-04 TERM-SPLIT, Scope.lean Replay.split. Resolve the guard
//! after a successful common prefix and derive both polarities here.
//! Neither a source position nor a caller-supplied assumption selects
//! the proof obligation. Even an omitted else has a negative obligation.
use super::{Context, Evidence, Instance, Leaf, Open, Replay, Result, Term};
use crate::syntax::{
    ArithmeticStep, BranchTest, Comparison, Expr, GuardArm, Pos, Proof, ProofKind, ProofLine, Use,
};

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
    ) -> std::result::Result<Replay<'p, 'p>, Box<Open>> {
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
            Some(open) => Err(Box::new(open)),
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
    // Allow one full-sized condition in both polarities, including
    // the implication and false nodes introduced by negation.
    let mut remaining = crate::core::EXPRESSION_NODES * 2 + 2;
    let tests = match test {
        BranchTest::If(expr) => std::slice::from_ref(expr),
        BranchTest::Cases(tests) => tests.as_slice(),
        BranchTest::Compare { left, right, order } => {
            return comparison(cx, proof.pos, left, right, order, arms, &mut remaining);
        }
    };
    if tests.is_empty() || arms.len() != tests.len() + 1 {
        return Err(proof
            .pos
            .error("expected a positive arm for each test and a final fallback"));
    }
    // Bound both replay forks and the total guard volume visited across
    // paths. Early tests recur in every later arm, including the default.
    if tests.len() > BranchTest::MAX_TESTS {
        return Err(proof.pos.error(format!(
            "too many ordered tests (maximum {})",
            BranchTest::MAX_TESTS
        )));
    }
    let mut missed = Vec::new();
    let mut result = Vec::with_capacity(arms.len());
    // R-TERM-04, Ordered.lean Arms.compile. At iteration i, missed
    // contains exactly the negations of tests 0..i in the prefix scope.
    for (i, source) in arms.iter().enumerate() {
        let mut guards = missed.clone();
        if let Some(expr) = tests.get(i) {
            let condition = cx.theory.formula(expr, &cx.locals, source.pos)?;
            condition.require_size(1, source.pos)?;
            missed.push(Term::negate(condition.clone()));
            guards.push(condition);
        }
        let name = test.arm_name(i).expect("validated guard count");
        result.push(arm(name, source, guards, &mut remaining)?);
    }
    Ok(result)
}

fn arm<'p>(
    name: String,
    source: &'p GuardArm,
    guards: Vec<Term>,
    remaining: &mut usize,
) -> Result<Arm<'p>> {
    if !guards.iter().all(|t| t.fits(0, remaining)) {
        return Err(source
            .pos
            .error("combined branch guard size limit exceeded"));
    }
    Ok(Arm {
        name,
        source,
        guards,
    })
}

// R-TERM-04 TERM-COMPARE, Ordered.lean equal_case. Split on a < b,
// then b < a. If neither holds, integer antisymmetry gives a = b.
// Each branch sees only its own positive fact, regardless of position.
fn comparison<'p>(
    cx: &Context<'_>,
    pos: Pos,
    left: &Expr,
    right: &Expr,
    order: &[Comparison],
    arms: &'p [GuardArm],
    remaining: &mut usize,
) -> Result<Vec<Arm<'p>>> {
    use Comparison::*;
    if arms.len() != 3
        || order.len() != 3
        || ![Less, Equal, Greater].iter().all(|t| order.contains(t))
    {
        return Err(pos.error("comparison requires Less, Equal and Greater exactly once each"));
    }
    let env = &cx.theory.env;
    let a = env.lower(left, &cx.locals, pos)?;
    let b = env.lower(right, &cx.locals, pos)?;
    // The reserved rank checks both operand sorts before building equality.
    let less = env.int_less(a.clone(), b.clone(), pos)?;
    let greater = env.int_less(b.clone(), a.clone(), pos)?;
    let equal = Term::eq(a, b);
    order
        .iter()
        .zip(arms)
        .map(|(tag, source)| {
            let fact = match tag {
                Less => &less,
                Equal => &equal,
                Greater => &greater,
            };
            arm(tag.name().into(), source, vec![fact.clone()], remaining)
        })
        .collect()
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
            let label = crate::replay::case_label(&arm.name);
            visit(&context, Some(&arm.name), leaf, goal, &mut branch).map_err(|mut e| {
                e.message = format!("{label}: {}", e.message);
                e
            })?;
            log.push(label);
            log.extend(branch.into_iter().map(|line| format!("  {line}")));
        }
        Ok(())
    }
}
