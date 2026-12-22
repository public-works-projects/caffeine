use super::{
    ArithmeticStep, Context, Evidence, Names, Open, Outcome, ProofLine, Result, Term, USE_NODES,
    Use, UseError, arithmetic, ground, notes,
};

// R-TERM-04 TERM-PREFIX. Facts, witnesses, and application indices
// advance together. Each budget belongs to the entire proof path.
pub(super) struct Replay<'a, 'p> {
    scope: Context<'a>,
    facts: Vec<Term>,
    used: Names,
    budget: usize,
    applications: Vec<Option<Term>>,
    arithmetic: arithmetic::Arithmetic,
    last: Option<&'p ArithmeticStep>,
}

impl<'a, 'p> Replay<'a, 'p> {
    pub(super) fn new(cx: &Context<'a>, goal: &Term) -> Self {
        Self {
            scope: cx.clone(),
            facts: cx
                .proofs
                .values()
                .filter(|f| !f.has_quantifier())
                .cloned()
                .collect(),
            used: Names::new(),
            budget: USE_NODES,
            applications: Vec::new(),
            arithmetic: arithmetic::Arithmetic::new(goal),
            last: None,
        }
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
            ProofLine::Arithmetic(_) if advisory => return Ok(None),
            ProofLine::Arithmetic(step) => self.derive(step, observe),
        };
        match result {
            Ok(()) => Ok(None),
            Err(UseError::Malformed(e)) => Err(e),
            Err(UseError::Limit) => {
                let message = match line {
                    ProofLine::Use(item) if advisory => return Err(item.pos.error(
                        "termination row extraction exceeded the use instantiation size or depth limit",
                    )),
                    ProofLine::Use(_) => "use instantiation size or depth limit exceeded",
                    ProofLine::Arithmetic(_) => "arithmetic certificate exceeds the checking budget",
                };
                Ok(Some(Open::message(message)))
            }
        }
    }

    pub(super) fn finish(self, goal: &Term, complete: bool) -> Outcome {
        if self.scope.group.as_ref().is_some_and(|g| g.advisory()) {
            return Outcome::Open(Open::message("advisory call comparison"));
        }
        if let Some(reason) = notes::goal_blocker(goal, complete) {
            return Outcome::Open(Open::message(reason));
        }
        // CLOSE-OPAQUE. Retain ranked applications and add only explicit instances.
        match ground::refute(&self.scope.theory.env, &self.facts, goal) {
            Ok(()) => Outcome::Checked(self.used),
            Err(failure) => Outcome::Open(Open::ground(failure, self.last)),
        }
    }

    fn apply(
        &mut self,
        item: &Use,
        observe: &mut impl FnMut(Evidence<'_>),
    ) -> std::result::Result<(), UseError> {
        for name in &item.witnesses {
            if self.arithmetic.has_label(name) {
                return Err(item
                    .pos
                    .error(format!("'{name}' is already in scope, choose a fresh name"))
                    .into());
            }
        }
        let instance = self
            .scope
            .use_fact(item, &mut self.used, &mut self.budget)?;
        observe(Evidence::Application(item, &instance, &self.scope.locals));
        self.applications.push(arithmetic::whole_fact(&instance));
        self.facts.extend(instance.facts);
        Ok(())
    }

    fn derive(
        &mut self,
        step: &'p ArithmeticStep,
        observe: &mut impl FnMut(Evidence<'_>),
    ) -> std::result::Result<(), UseError> {
        let value = self
            .arithmetic
            .check(&self.scope, &self.applications, step)?;
        observe(Evidence::Arithmetic(
            step,
            &value,
            self.arithmetic.depends_on_goal(&step.name),
        ));
        self.facts.push(value);
        self.last = Some(step);
        Ok(())
    }
}
