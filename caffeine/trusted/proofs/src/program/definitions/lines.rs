//! Reading one line of a definition, and what it says.
use super::*;

impl std::fmt::Display for Answer<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Value(value) => write!(out, "{value}"),
            Self::Holds(yes) => write!(out, "{yes}"),
            Self::Same(formula) => write!(out, "{formula}"),
        }
    }
}

impl<'a> Answer<'a> {
    pub(super) fn says(&self, call: Term<'a>) -> Formula<'a> {
        match self {
            Self::Value(value) => Formula::Atomic(Atom::Equal(call, value.clone())),
            Self::Holds(true) => Formula::Atomic(Atom::Predicate(call)),
            Self::Holds(false) => Formula::Not(Box::new(Formula::Atomic(Atom::Predicate(call)))),
            Self::Same(formula) => {
                let call = Formula::Atomic(Atom::Predicate(call));
                Formula::Iff(Box::new(call), Box::new(formula.clone()))
            }
        }
    }

    // What must follow for two answers to agree. None if they are the same.
    pub(super) fn agrees(&self, other: &Self) -> Option<Formula<'a>> {
        Some(match (self, other) {
            (Self::Value(one), Self::Value(other)) if one != other => {
                Formula::Atomic(Atom::Equal(one.clone(), other.clone()))
            }
            (Self::Holds(one), Self::Holds(other)) if one != other => Formula::False,
            (Self::Same(formula), Self::Holds(yes)) | (Self::Holds(yes), Self::Same(formula)) => {
                match yes {
                    true => formula.clone(),
                    false => Formula::Not(Box::new(formula.clone())),
                }
            }
            (Self::Same(one), Self::Same(other)) if one != other => {
                Formula::Iff(Box::new(one.clone()), Box::new(other.clone()))
            }
            _ => return None,
        })
    }
}

impl<'a> Book<'a> {
    // The left side comes after its condition but gives it names. So first
    // find it, then read the whole line.
    pub(super) fn entry(&self, p: &mut Reader<'a>, body: &Body<'a>) -> Result<Entry<'a>> {
        let head = &body.head;
        let start = p.here().start;
        let otherwise = p.eat("else");
        let from = p.place();
        p.side()?;
        let conditional = p.eat("implies");
        if !conditional {
            p.go(from);
        }
        let grouped = conditional && p.eat("(");
        let denied = head.output.is_none() && p.eat("not");
        let example = match head.output {
            Some(_) => format!("{}(..) = ..", head.name),
            None => format!("{}(..) iff ..", head.name),
        };
        let shape = format!(
            "Every line must say what `{}` is, as in `{example}`",
            head.name
        );
        if p.current() != head.name {
            return fail("invalid", p.here(), shape);
        }
        let (shapes, names, mut own) = self.left_side(p, head)?;
        let after = p.place();
        p.short = names;
        p.strict = true;
        if conditional {
            p.go(from);
            let begin = p.here().start;
            let condition = p.side()?;
            let span = p.through(begin);
            self.signature.formula(&condition, &head.params, &span)?;
            own.push(condition);
            p.go(after);
        }
        let answer = self.answer(p, head, denied, &shape)?;
        p.end_relation()?;
        if grouped {
            p.expect(")")?;
        }
        p.short.clear();
        p.strict = false;
        if matches!(p.current(), "=" | "and" | "or") {
            return fail("invalid", p.here(), shape);
        }
        if p.current() == "by" {
            return fail(
                "unsupported",
                p.here(),
                "A line of a definition takes no reason. What `decreases` compares are forms",
            );
        }
        let span = p.through(start);
        let above = &body.entries;
        if otherwise && above.is_empty() {
            return fail("invalid", span, "Write a line before `else`");
        }
        if !otherwise && above.last().is_some_and(|entry| entry.otherwise) {
            return fail(
                "invalid",
                span,
                "After an `else` line every line needs `else`",
            );
        }
        // Compare [KraussFunctionsTutorial] "fun vs. function", the option
        // `sequential`: there every line is read after those above it. Here
        // only a line with `else` is. As under "Domain predicates" there, a
        // function may be left open, and nothing is known at a missing form.
        let mut guard = vec![];
        for entry in above.iter().filter(|_| otherwise) {
            guard.push(match all(entry.own.clone()) {
                Some(own) => Formula::Not(Box::new(own)),
                None => Formula::False,
            });
        }
        guard.extend(own.iter().cloned());
        Ok(Entry {
            span,
            otherwise,
            shapes,
            own,
            guard,
            answer,
        })
    }

    // What comes after the left side.
    fn answer(
        &self,
        p: &mut Reader<'a>,
        head: &Head<'a>,
        denied: bool,
        shape: &str,
    ) -> Result<Answer<'a>> {
        let begin = p.here().start;
        Ok(match head.output {
            Some(sort) => {
                if !p.eat("=") {
                    return fail("invalid", p.here(), shape);
                }
                let value = p.value()?;
                let span = p.through(begin);
                self.signature
                    .check(&value, &head.params, Some(sort), &span)?;
                Answer::Value(value)
            }
            None if !denied && p.eat("iff") => {
                let formula = p.side()?;
                let span = p.through(begin);
                self.signature.formula(&formula, &head.params, &span)?;
                Answer::Same(formula)
            }
            None => Answer::Holds(!denied),
        })
    }

    fn left_side(
        &self,
        p: &mut Reader<'a>,
        head: &Head<'a>,
    ) -> Result<(Vec<Shape<'a>>, patterns::Short<'a>, Vec<Formula<'a>>)> {
        let pattern = p.pattern(0)?;
        let args = pattern.args.unwrap_or_default();
        if args.len() != head.params.len() {
            return fail(
                "invalid",
                pattern.span,
                format!(
                    "`{}` has {} inputs, found {}. Write `_` for one you do not need",
                    head.name,
                    head.params.len(),
                    args.len()
                ),
            );
        }
        let (mut shapes, mut names, mut tests) = (vec![], vec![], vec![]);
        for (arg, param) in args.iter().zip(&head.params) {
            let value = param.local();
            let (term, shape) = self.pattern(arg, &value, param.sort, (p, &[]), &mut names)?;
            if matches!(shape, Shape::Form(..)) {
                tests.push(Formula::Atomic(Atom::Equal(value, term)));
            }
            shapes.push(shape);
        }
        Ok((shapes, names, tests))
    }
}
