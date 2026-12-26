//! What stands behind a line: what the statement or definition named after
//! `by` says at the values given to it.
use super::*;
use caffeine_language::types::{Name, Symbol};

/// What is cited, with its values, and what it says there.
pub(super) type Said<'a> = (Term<'a>, Formula<'a>);

impl<'a> Proof<'a> {
    pub(super) fn derive(
        &mut self,
        book: &Book<'a>,
        formula: Formula<'a>,
        reason: Formula<'a, Word<'a>>,
        span: &Span,
        fuel: &mut usize,
    ) -> Result<()> {
        let compares = matches!(&reason, Formula::Atomic(Atom::Predicate(term)) if term.compares());
        match reason {
            Formula::Atomic(Atom::Predicate(Term {
                name, args: None, ..
            })) if name.text() == "refl" => {
                let approval = match formula.atom() {
                    Some(Atom::Equal(..)) => self.confirm(&[], &formula, span)?,
                    _ => None,
                };
                let Some(approval) = approval else {
                    return fail(
                        "invalid",
                        span.clone(),
                        format!(
                            "refl requires the same term on both sides of `=`, found {formula}"
                        ),
                    );
                };
                self.record(self.active, formula, Origin::Refl(approval), span)
            }
            Formula::Atomic(Atom::Predicate(rule))
                if book.defines()
                    && self.uses.as_ref().is_some_and(|uses| {
                        rule.name.text() == self.name || uses.ways.contains_key(rule.name.text())
                    }) =>
            {
                let ((rule, says), instance) = self.itself(book, (&rule, &formula), span, fuel)?;
                self.compared(
                    book,
                    (formula, instance),
                    None,
                    Citation::Own(rule, says),
                    span,
                )
            }
            Formula::Atomic(Atom::Predicate(rule))
                if !compares && !book.signature.symbols.contains_key(rule.name.text()) =>
            {
                let (rule, instance) = self.specialize(book, &rule, span, fuel)?;
                self.compared(book, (formula, instance), None, Citation::Rule(rule), span)
            }
            Formula::Atomic(Atom::Predicate(call))
                if !compares
                    && book.signature.symbols[call.name.text()].output.is_some()
                    && book.defines() =>
            {
                let (call, says) = self.defined(book, &call, span, fuel)?;
                self.compared(
                    book,
                    (formula, says),
                    None,
                    Citation::Definition(call),
                    span,
                )
            }
            reason => self.by_facts(book, formula, &reason, span, fuel),
        }
    }

    // `F by G`, where G is known here, or what a definition says.
    fn by_facts(
        &mut self,
        book: &Book<'a>,
        formula: Formula<'a>,
        reason: &Formula<'a, Word<'a>>,
        span: &Span,
        fuel: &mut usize,
    ) -> Result<()> {
        let locals = &book.specs[self.name].params;
        let reason = book.signature.formula(reason, locals, span)?;
        let mut calls = vec![];
        reason.predicates(&mut calls);
        calls.retain(|call| book.definitions.contains_key(call.name.text()));
        calls.sort_unstable();
        calls.dedup();
        let says = calls
            .iter()
            .map(|call| Ok(self.defined(book, call, span, fuel)?.1));
        let mut says = says.collect::<Result<Vec<_>>>()?;
        let citation = match &reason {
            Formula::Atomic(Atom::Predicate(call)) if !says.is_empty() => {
                Citation::Definition(call.clone())
            }
            _ => Citation::Local,
        };
        let says = match says.len() {
            0 | 1 => says.pop(),
            _ => Some(Formula::And(says)),
        };
        // The predicate alone may be known, or only its specs say it.
        let told = match reason.atom() {
            Some(Atom::Predicate(call)) => book.said_in(call.name.text()),
            _ => None,
        };
        let line = says.is_none().then(|| (formula.clone(), reason.clone()));
        let mut result = self.compared(book, (formula, reason), says, citation, span);
        if let (Err(refused), Some((claim, facts))) = (&result, line) {
            result = self.add_up(book, claim, &facts, refused.clone(), span);
        }
        result.map_err(|mut error| {
            error.message += &told.map_or_else(String::new, |told| format!(". {told}"));
            error
        })
    }

    // The lines of a definition at these values.
    pub(super) fn defined<N: Name<'a>>(
        &mut self,
        book: &Book<'a>,
        call: &Term<'a, N>,
        span: &Span,
        fuel: &mut usize,
    ) -> Result<Said<'a>> {
        let name = call.name.text();
        let Some(definition) = book.definitions.get(name) else {
            let message = match self.forms.named(name) {
                Some(_) => format!("`{name}` is a form. It is no reason"),
                None => match book.said_in(name) {
                    Some(told) => format!("No statement has the name `{name}`. {told}"),
                    None => format!("No `def spec` says what `{name}` is"),
                },
            };
            return fail("invalid", span.clone(), message);
        };
        let args = call.args.as_deref().unwrap_or_default();
        arity(call, args.len(), definition.params.len(), span)?;
        // The proofs that it rests on count as cited here.
        for proof in &book.by_definition[name] {
            let uses = self.uses.as_ref();
            let refusal = match uses.and_then(|uses| uses.cited.get(proof)) {
                Some(refusal) => refusal.clone(),
                None => Some(format!("Write `{name}` directly after `by`")),
            };
            if let Some(message) = refusal {
                return fail("invalid", span.clone(), message);
            }
            self.dependencies.insert(proof);
        }
        self.at_values(
            book,
            call,
            &definition.params,
            &definition.says,
            (span, fuel),
        )
    }

    // `valid f(..)` or `total f(..)` where no proof says it. What the checker
    // sees by itself holds without one, and rests on nothing.
    fn unproved(
        &mut self,
        book: &Book<'a>,
        (word, function): (&str, &str),
        reason: &Term<'a, Word<'a>>,
        span: &Span,
        fuel: &mut usize,
    ) -> Result<Said<'a>> {
        let name = reason.name.text();
        let refuse = |message: String| fail("invalid", span.clone(), message);
        let Some(meaning) = book.meanings.get(function) else {
            return refuse(format!(
                "No `def spec` says what `{function}` is, so `{name}` says nothing"
            ));
        };
        if word == "valid" {
            return refuse(format!(
                "The checker sees by itself that the steps of `{function}` agree. Cite the two \
                 steps instead of `{name}`"
            ));
        }
        let Some(covers) = &meaning.covers else {
            return refuse(format!(
                "The checker does not see that the steps of `{function}` leave nothing out. Only \
                 `proof {name}` could show it, and there is none"
            ));
        };
        if matches!(&covers.says, Formula::Not(inner) if **inner == Formula::False) {
            return refuse(format!(
                "One step of `{function}` has no condition, so `{name}` says nothing. Cite that step"
            ));
        }
        self.at_values(book, reason, &covers.params, &covers.says, (span, fuel))
    }

    pub(super) fn specialize(
        &mut self,
        book: &Book<'a>,
        reason: &Term<'a, Word<'a>>,
        span: &Span,
        fuel: &mut usize,
    ) -> Result<Said<'a>> {
        if !book.specs.contains_key(reason.name.text())
            && let Some((word, function)) = reason.name.text().split_once(' ')
        {
            return self.unproved(book, (word, function), reason, span, fuel);
        }
        if let Some(uses) = &self.uses
            && book.specs.contains_key(reason.name.text())
        {
            // A name that the first reading did not see is never used.
            let refusal = match uses.cited.get(reason.name.text()) {
                Some(refusal) => refusal.clone(),
                None => Some(format!("Write `{}` directly after `by`", reason.name)),
            };
            if let Some(message) = refusal {
                return fail("invalid", span.clone(), message);
            }
            return self.instance(book, reason, span, fuel);
        }
        let known = book.standing.postulated(reason.name.text())
            || book.standing.proved(reason.name.text())
            || book.unfinished.contains(reason.name.text());
        if known && !book.offered.contains(reason.name.text()) {
            let (own, name) = (self.name, reason.name.text());
            let mut message = format!("`{own}` cannot be used in a proof of `{own}`");
            if name != own {
                message = format!("`{name}` rests on `{own}`. {message}");
            }
            return fail("invalid", span.clone(), message);
        }
        if !known {
            let name = reason.name.text();
            let message = format!("No earlier postulate or completed proof named `{name}`");
            return fail("invalid", span.clone(), message);
        }
        self.instance(book, reason, span, fuel)
    }

    // What a statement says at the values given to it. No line can use a
    // statement without this, so here it is recorded.
    pub(super) fn instance(
        &mut self,
        book: &Book<'a>,
        reason: &Term<'a, Word<'a>>,
        span: &Span,
        fuel: &mut usize,
    ) -> Result<Said<'a>> {
        let rule = &book.specs[reason.name.text()];
        if rule.name != self.name {
            self.dependencies.insert(rule.name);
        }
        self.at_values(book, reason, &rule.params, &rule.statement, (span, fuel))
    }

    fn at_values<N: Name<'a>>(
        &mut self,
        book: &Book<'a>,
        reason: &Term<'a, N>,
        params: &[Parameter<'a>],
        says: &Formula<'a>,
        (span, fuel): (&Span, &mut usize),
    ) -> Result<Said<'a>> {
        if reason.args.is_none() {
            return fail(
                "invalid",
                span.clone(),
                "Write the rule arguments in parentheses",
            );
        }
        let call = self.at_types(book, reason, params, span)?;
        let names = params.iter().map(|param| param.name);
        let substitution = names.zip(call.args.iter().flatten()).collect();
        let says = says.instantiate(&substitution, fuel, span)?;
        let says = self.sure(book, says, span)?;
        Ok((call, says))
    }

    /// What is named with a value for each of its inputs, once these have the
    /// right types.
    pub(super) fn at_types<N: Name<'a>>(
        &self,
        book: &Book<'a>,
        call: &Term<'a, N>,
        params: &[Parameter<'a>],
        span: &Span,
    ) -> Result<Term<'a>> {
        let locals = &book.specs[self.name].params;
        let args = call.args.as_deref().unwrap_or_default();
        arity(call, args.len(), params.len(), span)?;
        let check = |(param, arg): (&Parameter<'a>, _)| {
            (book.signature).check(arg, locals, Some(&param.sort), span)
        };
        let args = params.iter().zip(args).map(check);
        let args = args.collect::<Result<_>>()?;
        Ok(Term::call(Symbol::plain(call.name.text()), args))
    }
}
