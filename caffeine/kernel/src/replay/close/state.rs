use super::guards::Arm;
use super::{
    ArithmeticStep, Context, Evidence, Names, Open, Outcome, ProofLine, Result, Term, USE_NODES,
    Use, UseError, arithmetic, ground, notes,
};

use crate::syntax::{Expr, Pos};
use std::ops::ControlFlow;

// R-TERM-04 TERM-PREFIX. Facts, witnesses, and application indices
// advance together. Each budget belongs to the entire proof path.
#[derive(Clone)]
pub(super) struct Replay<'a, 'p> {
    pub(super) scope: Context<'a>,
    facts: Vec<Term>,
    descent: super::descent::Claims,
    private: Vec<Term>,
    suspended: Option<Vec<Term>>,
    result: Term,
    claims: Vec<(Pos, &'p Expr)>,
    next: usize,
    frozen: Option<Term>,
    used: Names,
    budget: usize,
    applications: Vec<Option<Term>>,
    arithmetic: arithmetic::Arithmetic,
    last: Option<&'p ArithmeticStep>,
}

impl<'a, 'p> Replay<'a, 'p> {
    pub(super) fn new(cx: &Context<'a>, goal: &Term, lines: &'p [ProofLine]) -> Self {
        Self {
            scope: cx.clone(),
            descent: super::descent::Claims::default(),
            facts: cx
                .proofs
                .values()
                .filter(|f| !f.has_quantifier())
                .cloned()
                .collect(),
            private: Vec::new(),
            suspended: None,
            result: goal.clone(),
            claims: Self::claims(lines),
            next: 0,
            frozen: None,
            used: Names::new(),
            budget: USE_NODES,
            applications: Vec::new(),
            arithmetic: arithmetic::Arithmetic::new(goal),
            last: None,
        }
    }

    fn claims(lines: &'p [ProofLine]) -> Vec<(Pos, &'p Expr)> {
        lines
            .iter()
            .filter_map(|line| match line {
                ProofLine::Check { pos, statement } => Some((*pos, statement)),
                _ => None,
            })
            .collect()
    }

    // R-TERM-04 TERM-SPLIT. Fork the committed prefix. The child gets
    // the remaining path budget and its own assumptions and local checks.
    pub(super) fn branch(&self, lines: &'p [ProofLine], arm: &Arm<'_>) -> Result<Self> {
        let mut child = self.clone();
        child.scope.locals.extend(arm.fields.clone());
        child.used.extend(arm.dependency.iter().cloned());
        if let Some(group) = &mut child.scope.group {
            group.guard(&arm.name);
        }
        let pos = arm.source.pos;
        for (i, guard) in arm.guards.iter().enumerate() {
            let label = format!("$guard.{i}");
            child.scope.fresh(&label, pos)?;
            if child.arithmetic.has_label(&label) {
                return Err(pos.error("branch guard conflicts with an arithmetic label"));
            }
            child.scope.proofs.insert(label, guard.clone());
            if !guard.has_quantifier() {
                child.facts.push(guard.clone());
            }
        }
        child.claims = Self::claims(lines);
        child.next = 0;
        if !child.claims.is_empty() && !child.private.is_empty() {
            child.arithmetic.suspend_goal();
            child.suspended = Some(std::mem::take(&mut child.private));
            child.last = None;
        }
        Ok(child)
    }

    pub(super) fn require_fresh_branch_field(&self, name: &str, pos: Pos) -> Result<()> {
        if self.arithmetic.has_label(name) {
            return Err(pos.error(format!("'{name}' is already in scope, choose a fresh name")));
        }
        self.scope.fresh(name, pos)
    }

    pub(super) fn run(
        &mut self,
        lines: &'p [ProofLine],
        mut observe: impl FnMut(Evidence<'_>),
    ) -> Result<Option<Open>> {
        for line in lines {
            if let Some(open) = self.advance(line, &mut observe)? {
                return Ok(Some(open));
            }
        }
        Ok(None)
    }

    /// Both the checker and cursor inspection stop at the first failure.
    /// Only successful transitions publish evidence. Discard the working
    /// state on failure, including any partially introduced witnesses.
    pub(super) fn advance(
        &mut self,
        line: &'p ProofLine,
        observe: &mut impl FnMut(Evidence<'_>),
    ) -> Result<Option<Open>> {
        let advisory = self.scope.group.as_ref().is_some_and(|g| g.advisory());
        let result = match line {
            ProofLine::Use(item) => self.apply(item, observe),
            // Call collection must reach later uses in incomplete proofs.
            ProofLine::Arithmetic(_) | ProofLine::Check { .. } if advisory => return Ok(None),
            ProofLine::Arithmetic(step) => self.derive(step, observe).map(|()| None),
            ProofLine::Check { .. } => return self.check_statement(observe),
        };
        match result {
            Ok(open) => Ok(open),
            Err(UseError::Malformed(e)) => Err(e),
            Err(UseError::Limit) => {
                let message = match line {
                    ProofLine::Use(item) if advisory => return Err(item.pos.error(
                        "termination row extraction exceeded the use instantiation size or depth limit",
                    )),
                    ProofLine::Use(_) => "use instantiation size or depth limit exceeded",
                    ProofLine::Arithmetic(_) | ProofLine::Check { .. } => "arithmetic certificate exceeds the checking budget",
                };
                let mut open = Open::message(message);
                // A use can exhaust the budget after introducing only
                // part of its working. Never lower a target in that state.
                open.interrupted_at = Some(match line {
                    ProofLine::Use(item) => item.pos,
                    ProofLine::Arithmetic(step) => step.pos,
                    ProofLine::Check { pos, .. } => *pos,
                });
                open.checkpoint = self.pending().map(|(i, pos)| (i, pos, None));
                Ok(Some(open))
            }
        }
    }

    pub(super) fn finish(mut self, goal: &Term, complete: bool) -> Outcome {
        if self.scope.group.as_ref().is_some_and(|g| g.advisory()) {
            return Outcome::Open(Open::message("advisory call comparison"));
        }
        if let Some(reason) = notes::goal_blocker(goal, complete) {
            return Outcome::Open(Open::message(reason));
        }
        match self.refute(goal) {
            None => Outcome::Checked(self.used),
            Some(open) => Outcome::Open(open),
        }
    }

    fn refute(&mut self, target: &Term) -> Option<Open> {
        let saved = self.facts.len();
        self.facts.append(&mut self.private);
        self.scope
            .theory
            .ordering_instances(&mut self.facts, target, &mut self.used);
        let result = ground::refute(&self.scope.theory.env, &self.facts, target);
        self.facts.truncate(saved);
        result.err().map(|failure| Open::ground(failure, self.last))
    }

    // R-POINT-02. Read only the next target, never its later evidence.
    // Fix its interpretation before an @goal row can use it.
    fn claim(&self) -> Result<Term> {
        if let Some(term) = &self.frozen {
            return Ok(term.clone());
        }
        let (pos, statement) = self.claims[self.next];
        self.scope
            .theory
            .formula(statement, &self.scope.locals, pos)
    }

    pub(super) fn pending(&self) -> Option<(usize, Pos)> {
        self.claims.get(self.next).map(|(pos, _)| (self.next, *pos))
    }

    pub(super) fn next_statement(&self) -> Option<(usize, Option<Term>)> {
        self.pending().map(|(i, _)| (i, self.claim().ok()))
    }

    // [Gentzen1935I] G. Gentzen, Untersuchungen über das logische
    // Schließen I (1935), §§II.2.21 and II.3, pp. 185–187.
    // Compare discharge of a scoped assumption.
    // Local rule R-POINT-02 discharges ¬P and every dependent row before
    // publishing P. No private proof step can become a later premise.
    fn check_statement(&mut self, observe: &mut impl FnMut(Evidence<'_>)) -> Result<Option<Open>> {
        let claim = self.claim()?;
        let pos = self.claims[self.next].0;
        let failure = if super::account(&claim, &mut self.budget).is_err() {
            Some(Open::message("statement checks exceed the replay budget"))
        } else if let Some(reason) = notes::goal_blocker(&claim, true) {
            Some(Open::message(reason))
        } else {
            self.refute(&claim)
        };
        if let Some(mut open) = failure {
            open.message = format!("could not establish `close {claim}`. {}", open.message);
            open.checkpoint = Some((self.next, pos, Some(claim)));
            return Ok(Some(open));
        }
        self.arithmetic.reset_goal(&self.result);
        self.last = None;
        self.frozen = None;
        observe(Evidence::Statement(self.next, &claim));
        self.descent.commit(pos, &claim);
        self.facts.push(claim);
        self.next += 1;
        if self.next == self.claims.len()
            && let Some(rows) = self.suspended.take()
        {
            self.private = rows;
            self.arithmetic.resume_goal();
        }
        Ok(None)
    }

    fn apply(
        &mut self,
        item: &Use,
        observe: &mut impl FnMut(Evidence<'_>),
    ) -> std::result::Result<Option<Open>, UseError> {
        for name in &item.witnesses {
            if self.arithmetic.has_label(name) {
                return Err(item
                    .pos
                    .error(format!("'{name}' is already in scope, choose a fresh name"))
                    .into());
            }
        }
        let prepared = self
            .scope
            .prepare_use(item, &mut self.used, &mut self.budget)?;
        let licensed_by = if let Some(decrease) = prepared.decrease {
            super::account(&decrease, &mut self.budget)?;
            match self.descent.license(item, decrease) {
                ControlFlow::Continue(pos) => Some(pos),
                ControlFlow::Break(open) => return Ok(Some(open)),
            }
        } else {
            None
        };
        let facts = super::witness::introduce(&mut self.scope, item, prepared.formula)?;
        for fact in &facts {
            super::account(fact, &mut self.budget)?;
        }
        let instance = super::Instance {
            arguments: prepared.arguments,
            facts,
            licensed_by,
        };
        observe(Evidence::Application(item, &instance, &self.scope.locals));
        self.applications.push(arithmetic::whole_fact(&instance));
        self.facts.extend(instance.facts);
        Ok(None)
    }

    fn derive(
        &mut self,
        step: &'p ArithmeticStep,
        observe: &mut impl FnMut(Evidence<'_>),
    ) -> std::result::Result<(), UseError> {
        if self.frozen.is_none() && self.next < self.claims.len() && step.references_goal() {
            let claim = self.claim().map_err(|error| {
                step.pos.error(format!(
                    "cannot use @goal here. Its target must already be in scope. {}",
                    error.message
                ))
            })?;
            self.arithmetic.reset_goal(&claim);
            self.frozen = Some(claim);
        }
        let value = self
            .arithmetic
            .check(&self.scope, &self.applications, step)?;
        let private = self.arithmetic.depends_on_goal(&step.name);
        observe(Evidence::Arithmetic(step, &value, private));
        if private {
            self.private.push(value);
        } else {
            self.facts.push(value);
        }
        self.last = Some(step);
        Ok(())
    }
}
