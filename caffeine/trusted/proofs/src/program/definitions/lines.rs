//! Taking a `def spec` apart into lines, and turning each into what it says
//! about the inputs of its function. Local derivation. A left side
//! `f(Cons(x, r))` supposes that the input `v` is `Cons(head(v), tail(v))`,
//! and x stands for `head(v)`, as in a heading of `match`. Everything that a
//! line uses stands on its left side, so it is an implication about the
//! inputs alone.
use super::*;
use caffeine_language::read::{Text, all};

impl std::fmt::Display for Answer<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Value(value) => write!(out, "{value}"),
            Self::Holds(yes) => write!(out, "{yes}"),
            Self::Same(formula) => write!(out, "{formula}"),
        }
    }
}

// A line with the conditions around it.
struct Bare<'a> {
    says: Formula<'a>,
    guard: Vec<Formula<'a>>,
    span: Span,
}

// What each input of a spec stands for.
pub(super) type Meant<'a> = BTreeMap<&'a str, Term<'a>>;

// `A implies ..` and `.. and ..` on one line.
fn peel<'a>(
    formula: &Formula<'a>,
    mut guard: Vec<Formula<'a>>,
    span: &Span,
    lines: &mut Vec<Bare<'a>>,
) {
    match formula {
        Formula::And(parts) => {
            for part in parts {
                peel(part, guard.clone(), span, lines);
            }
        }
        Formula::Implies(test, says) => {
            guard.push((**test).clone());
            peel(says, guard, span, lines);
        }
        _ => lines.push(Bare {
            says: formula.clone(),
            guard,
            span: span.clone(),
        }),
    }
}

// The left side, and what it is said to be.
fn sides<'t, 'a>(formula: &'t Formula<'a>) -> Option<(&'t Term<'a>, Answer<'a>)> {
    let called = |formula: &'t Formula<'a>| match formula {
        Formula::Atomic(Atom::Predicate(left)) => Some(left),
        _ => None,
    };
    Some(match formula {
        Formula::Atomic(Atom::Equal(left, value)) => (left, Answer::Value(value.clone())),
        Formula::Not(inner) => (called(inner)?, Answer::Holds(false)),
        Formula::Iff(left, same) => (called(left)?, Answer::Same((**same).clone())),
        _ => (called(formula)?, Answer::Holds(true)),
    })
}

// The same value for the inputs of the function. A name that stands for
// nothing there is kept in `missing`.
pub(super) fn moved<'a>(
    old: &Term<'a>,
    meant: &Meant<'a>,
    missing: &mut Option<&'a str>,
) -> Term<'a> {
    let Some(args) = &old.args else {
        return meant.get(old.name.text()).cloned().unwrap_or_else(|| {
            missing.get_or_insert(old.name.text());
            old.clone()
        });
    };
    let args = args.iter().map(|arg| moved(arg, meant, missing));
    Term {
        name: old.name.clone(),
        args: Some(args.collect()),
        short: old.short,
    }
}

// `7` or `-7`.
fn is_written_number(term: &Term) -> bool {
    match term.args.as_deref() {
        Some([]) => term.name.text().starts_with(|c: char| c.is_ascii_digit()),
        Some([inner]) => {
            term.name.text() == "-" && inner.name.text() != "-" && is_written_number(inner)
        }
        _ => false,
    }
}

fn mentions(term: &Term, name: &str) -> bool {
    let mut args = term.args.iter().flatten();
    term.args.is_none() && term.name.text() == name || args.any(|arg| mentions(arg, name))
}

// The equations and the other conditions, one by one.
pub(super) fn conditions<'t, 'a>(guard: &'t [Formula<'a>]) -> Vec<&'t Formula<'a>> {
    let each = guard.iter().flat_map(|part| match part {
        Formula::And(parts) => conditions(parts),
        _ => vec![part],
    });
    each.collect()
}

impl<'a> Program<'a> {
    pub(super) fn lines(
        &self,
        spec: &Spec<'a>,
        text: &Text<'a>,
        out: &mut Vec<About<'a>>,
    ) -> Result<()> {
        let signature = &self.book.signature;
        let mut lines = vec![];
        for line in &text.lines {
            let formula = |one| signature.formula(one, &spec.params, &line.span);
            let known = line.known.iter().map(formula).collect::<Result<_>>()?;
            peel(&formula(&line.says)?, known, &line.span, &mut lines);
        }
        for line in lines {
            out.push(self.line(spec.name, line)?);
        }
        Ok(())
    }

    fn line(&self, spec: &'a str, line: Bare<'a>) -> Result<About<'a>> {
        let Some((left, answer)) = sides(&line.says) else {
            return fail(
                "invalid",
                line.span,
                "By definition a line can only say what a function is, `f(..) = ..`, or a \
                 predicate, `P(..)`, `not P(..)` or `P(..) iff ..`. Anything else needs a proof",
            );
        };
        let known = self.inputs.get_key_value(left.name.text());
        let (Some((&function, (inputs, _))), Some(args)) = (known, &left.args) else {
            return fail(
                "invalid",
                line.span,
                format!(
                    "`{left}` stands on the left, so this line is about `{}`. That is no \
                     `function` or `predicate` that could be defined",
                    left.name
                ),
            );
        };
        if inputs.len() > PLACES.len() {
            let message = format!("`{function}` has too many inputs to be defined");
            return fail("unsupported", line.span, message);
        }
        let (mut meant, mut tests) = (Meant::new(), vec![]);
        for (at, arg) in args.iter().enumerate() {
            let value = place(at, inputs);
            let term = self.meet(arg, &value, (&mut meant, &mut tests), &line.span)?;
            if arg.args.is_some() && term != value {
                tests.push(Formula::Atomic(Atom::Equal(value, term)));
            }
        }
        let mut missing = None;
        let mut put = |term: &Term<'a>| moved(term, &meant, &mut missing);
        let guard = line.guard.iter().map(|part| part.map(&mut put));
        let guard: Vec<_> = tests.into_iter().chain(guard).collect();
        let answer = match answer {
            Answer::Value(value) => Answer::Value(put(&value)),
            Answer::Holds(yes) => Answer::Holds(yes),
            Answer::Same(formula) => Answer::Same(formula.map(&mut put)),
        };
        if let Some(name) = missing {
            return self.nowhere(name, left, &line);
        }
        let entry = Entry {
            span: line.span,
            spec,
            guard,
            answer,
        };
        Ok(About { function, entry })
    }

    fn nowhere<T>(&self, name: &str, left: &Term<'a>, line: &Bare<'a>) -> Result<T> {
        let mut message = format!(
            "`{name}` does not stand in `{left}`, so `{}` cannot depend on it",
            left.name
        );
        let taken = conditions(&line.guard)
            .into_iter()
            .find_map(|test| match test {
                Formula::Atomic(Atom::Equal(value, form)) => {
                    let form = self.book.signature.forms.of(form).map(|_| form)?;
                    (value.name != left.name && !mentions(value, name) && mentions(form, name))
                        .then_some((value, form))
                }
                _ => None,
            });
        if let Some((value, form)) = taken {
            message += &format!(
                ". An input of a spec stands for any value. Only a heading takes a part out of \
                 one: `match {value} {{ {form} {{ .. }} .. }}`"
            );
        }
        fail("invalid", line.span.clone(), message)
    }

    // The left side against an input: what each name in it stands for, and
    // what must hold. A name that comes twice asks for equal values.
    fn meet(
        &self,
        arg: &Term<'a>,
        value: &Term<'a>,
        found: (&mut Meant<'a>, &mut Vec<Formula<'a>>),
        span: &Span,
    ) -> Result<Term<'a>> {
        let (meant, tests) = found;
        let Some(args) = &arg.args else {
            if let Some(known) = meant.get(arg.name.text()) {
                tests.push(Formula::Atomic(Atom::Equal(value.clone(), known.clone())));
                return Ok(value.clone());
            }
            let mut named = value.clone();
            named.short = Some(arg.name.text());
            meant.insert(arg.name.text(), named.clone());
            return Ok(named);
        };
        if self.book.signature.numbers && is_written_number(arg) {
            tests.push(Formula::Atomic(Atom::Equal(value.clone(), arg.clone())));
            return Ok(value.clone());
        }
        let Some(form) = self.book.signature.forms.of(arg) else {
            let what = match arg.short {
                Some(_) => "is only a part of the value that its heading takes apart",
                None => "is neither",
            };
            let mut message = format!("On the left stand inputs and forms, and `{arg}` {what}");
            if self.book.signature.numbers && matches!(arg.name.text(), "+" | "-" | "*" | "^") {
                message +=
                    ". Write an input `n` there, and say in a condition which `n` it is about";
            }
            return fail("invalid", span.clone(), message);
        };
        let mut parts = vec![];
        for (arg, part) in args.iter().zip(&form.parts) {
            parts.push(self.meet(arg, &value.part(&part.0), (&mut *meant, &mut *tests), span)?);
        }
        Ok(Term::call(form.name.clone(), parts))
    }
}

/// `not (A and B)`, where these are conditions.
pub(super) fn denied<'a>(guard: &[Formula<'a>]) -> Option<Formula<'a>> {
    all(guard.to_vec()).map(|guard| Formula::Not(Box::new(guard)))
}
