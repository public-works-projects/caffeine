//! `def f(..)` with its lines. A line says what `f` is where its headings and
//! its condition hold. The names in a heading are short for parts of the
//! inputs, as in a `match`, so a line is an implication about the inputs.
use super::*;
use crate::guard::Guard;
use crate::measure::{Measure, Relation, circle, hint, unshown};
use crate::replay::Definition;
use caffeine_language::syntax::{Atom, Formula, Parameter, Term};
use caffeine_propagator::{Core, Shape, Sizes};
use std::collections::BTreeSet;

// Work for one question about a definition.
const QUESTION: usize = 262_144;

/// The first line of a definition, up to its brace.
pub(super) struct Head<'a> {
    name: &'a str,
    params: Vec<Parameter<'a>>,
    output: Option<&'a str>,
    span: Span,
    // Where its measure and its lines are read from.
    place: usize,
}

// What a line says that `f` is.
enum Answer<'a> {
    Value(Term<'a>),
    Holds(bool),
    Same(Formula<'a>),
}

struct Entry<'a> {
    span: Span,
    otherwise: bool,
    shapes: Vec<Shape<'a>>,
    // The headings and the condition, without what `else` adds.
    own: Vec<Formula<'a>>,
    guard: Vec<Formula<'a>>,
    answer: Answer<'a>,
}

struct Body<'a> {
    head: Head<'a>,
    measure: Option<Measure>,
    entries: Vec<Entry<'a>>,
}

// One place where a definition uses one from its own group, or itself.
struct Call<'a> {
    from: usize,
    entry: usize,
    to: usize,
    call: Term<'a>,
    // What its own line supposes there, besides the headings.
    known: Vec<Formula<'a>>,
}

fn all<'a>(mut parts: Vec<Formula<'a>>) -> Option<Formula<'a>> {
    match parts.len() {
        0 | 1 => parts.pop(),
        _ => Some(Formula::And(parts)),
    }
}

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
    fn says(&self, call: Term<'a>) -> Formula<'a> {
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
    fn agrees(&self, other: &Self) -> Option<Formula<'a>> {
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

// Two forms for one value. Then there is nothing to ask.
fn apart(one: &[Shape], other: &[Shape]) -> bool {
    one.iter().zip(other).any(|pair| match pair {
        (Shape::Form(a, one), Shape::Form(b, other)) => a != b || apart(one, other),
        _ => false,
    })
}

impl<'a> Entry<'a> {
    fn formula(&self, call: &Term<'a>) -> Formula<'a> {
        let says = self.answer.says(call.clone());
        match all(self.guard.clone()) {
            Some(guard) => Formula::Implies(Box::new(guard), Box::new(says)),
            None => says,
        }
    }
}

impl<'a> Body<'a> {
    fn call(&self) -> Term<'a> {
        let inputs = self.head.params.iter().map(Parameter::local);
        Term::call(self.head.name, inputs.collect())
    }

    // The inputs that some line asks for their form.
    fn asked(&self) -> Vec<usize> {
        let tested = |at: &usize| {
            let mut shapes = self.entries.iter().map(|entry| &entry.shapes[*at]);
            shapes.any(|shape| matches!(shape, Shape::Form(..)))
        };
        (0..self.head.params.len()).filter(tested).collect()
    }
}

impl<'a> Program<'a> {
    pub(super) fn definition_head(&mut self, p: &mut Reader<'a>) -> Result<Head<'a>> {
        let start = p.here().start;
        p.expect("def")?;
        let name = p.name()?;
        let params = match p.current() {
            "(" => p.list(Reader::parameter)?,
            _ => vec![],
        };
        let output = match p.eat("->") {
            true => Some(p.name()?),
            false => None,
        };
        let span = p.through(start);
        let inputs: Vec<_> = params.iter().map(|param| param.sort).collect();
        p.heads.insert(name, inputs.len());
        let kind = output.map_or("pred", |_| "fun");
        self.declarations.push((kind, name));
        let signature = &mut self.book.signature;
        signature.symbol(name, inputs, output, span.clone())?;
        Ok(Head {
            name,
            params,
            output,
            span,
            place: p.place(),
        })
    }

    /// Read every definition, then ask whether each can be meant.
    pub(super) fn definitions(&mut self, p: &mut Reader<'a>, heads: Vec<Head<'a>>) -> Result<()> {
        let mut bodies = vec![];
        for head in heads {
            p.go(head.place);
            bodies.push(self.book.body(p, head)?);
        }
        let mut work = caffeine_propagator::FILE;
        for body in &bodies {
            self.book.agree(p, body, &mut work)?;
        }
        self.book.shrink(p, &bodies, &mut work)?;
        // The proofs of the file have what is left.
        self.left = Some(work);
        for body in bodies {
            let call = body.call();
            let rules = body.entries.iter().map(|entry| entry.formula(&call));
            let rules = rules.map(|rule| rule.long(&|_| false)).collect();
            let head = body.head;
            let definition = Definition {
                params: head.params,
                span: head.span,
                says: all(rules).expect("a line"),
            };
            self.book.definitions.insert(head.name, definition);
        }
        Ok(())
    }
}

impl<'a> Book<'a> {
    fn body(&self, p: &mut Reader<'a>, head: Head<'a>) -> Result<Body<'a>> {
        let mut seen = BTreeSet::new();
        for param in &head.params {
            let name = param.name;
            if name == "_" {
                return fail("invalid", param.span.clone(), "Give this input a name");
            }
            if self.signature.taken(name) || !seen.insert(name) {
                return fail(
                    "invalid",
                    param.span.clone(),
                    format!("Input `{name}` is already in use. Rename the input."),
                );
            }
        }
        let measure = match p.decreases() {
            true => {
                let forms = &self.signature.forms;
                Some(Measure::read(p, &head.params, &|sort| forms.is_kind(sort))?)
            }
            false => None,
        };
        p.expect("{")?;
        let mut body = Body {
            head,
            measure,
            entries: vec![],
        };
        while !p.eat("}") {
            if p.current().is_empty() {
                return fail("invalid", p.here(), "Expected `}`");
            }
            let entry = self.entry(p, &body)?;
            let formula = entry.formula(&body.call());
            let guard = Guard {
                signature: &self.signature,
                locals: &body.head.params,
            };
            if let Some(need) = guard.needs(&formula).first() {
                let (part, value, tests) = (need.part, &need.value, need.tests());
                return fail(
                    "invalid",
                    entry.span,
                    format!(
                        "`{part}({value})` is there only if `{tests}`. Name it in the heading, \
                         or say so in the condition"
                    ),
                );
            }
            body.entries.push(entry);
        }
        if body.entries.is_empty() {
            let name = body.head.name;
            return fail(
                "invalid",
                body.head.span,
                format!(
                    "Say what `{name}` is. For one that stays open write `function` or `predicate`"
                ),
            );
        }
        Ok(body)
    }

    // The left side comes after its condition but gives it names. So first
    // find it, then read the whole line.
    fn entry(&self, p: &mut Reader<'a>, body: &Body<'a>) -> Result<Entry<'a>> {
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
        let begin = p.here().start;
        let answer = match head.output {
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
        };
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

    // [KraussFunctionsTutorial] "Avoiding automatic pattern splitting": two
    // lines may match one input if their answers are equal, one question for
    // each pair. Adapted: the equality is forced from the headings and the
    // conditions, and the lines themselves may not be used.
    // Compare [CockxEtAl2014] §5, Prop. 2, which may use the lines themselves.
    fn agree(&self, p: &Reader<'a>, body: &Body<'a>, work: &mut usize) -> Result<()> {
        let plain = body.entries.iter().filter(|entry| !entry.otherwise);
        let plain: Vec<_> = plain.collect();
        for (at, later) in plain.iter().enumerate() {
            for earlier in &plain[..at] {
                let Some(claim) = earlier.answer.agrees(&later.answer) else {
                    continue;
                };
                if apart(&earlier.shapes, &later.shapes) {
                    continue;
                }
                let both: Vec<_> = earlier.guard.iter().chain(&later.guard).collect();
                let forms = &self.signature.forms;
                let found = ask(later.span.clone(), work, |work| {
                    Core::follows(forms, &both, &claim, work)
                })?;
                if !found {
                    let [one, two] = [earlier, later].map(|entry| p.line_of(entry.span.start));
                    return fail(
                        "invalid",
                        later.span.clone(),
                        format!(
                            "Lines {one} and {two} can both apply, and it does not follow that \
                             they agree: {} and {}. Write `else` in front of line {two}, and of \
                             every line below it",
                            earlier.answer, later.answer
                        ),
                    );
                }
            }
        }
        Ok(())
    }

    // Local derivation. A definition that uses itself, or one that leads back
    // to it, must do so at smaller values, supposing what its line supposes.
    // In that question the values of the function are unknown, so whatever
    // they are, a line that applies looks only at smaller values. Then one
    // function that fits all lines can be built from below.
    fn shrink(&self, p: &Reader<'a>, bodies: &[Body<'a>], work: &mut usize) -> Result<()> {
        let number = |name: &str| bodies.iter().position(|body| body.head.name == name);
        let mut leads: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); bodies.len()];
        for (from, body) in bodies.iter().enumerate() {
            let calls = body.entries.iter().flat_map(|line| line.calls(&|_| true));
            leads[from].extend(calls.filter_map(|(call, _)| number(call.name)));
        }
        loop {
            let before: usize = leads.iter().map(BTreeSet::len).sum();
            for at in 0..leads.len() {
                let next: Vec<_> = leads[at].iter().flat_map(|&to| leads[to].clone()).collect();
                leads[at].extend(next);
            }
            if leads.iter().map(BTreeSet::len).sum::<usize>() == before {
                break;
            }
        }
        let mut calls = vec![];
        for (from, body) in bodies.iter().enumerate() {
            // Those that lead back. All others have their values already.
            let back = |name: &str| number(name).filter(|&to| leads[to].contains(&from));
            for (entry, line) in body.entries.iter().enumerate() {
                for (call, known) in line.calls(&|name| back(name).is_some()) {
                    if let Some(to) = back(call.name) {
                        let call = call.clone();
                        calls.push(Call {
                            from,
                            entry,
                            to,
                            call,
                            known,
                        });
                    }
                }
            }
        }
        let mut measures = BTreeMap::new();
        for call in &calls {
            let body = &bodies[call.from];
            if body.head.params.is_empty() {
                let name = body.head.name;
                return fail(
                    "invalid",
                    body.entries[call.entry].span.clone(),
                    format!(
                        "`{name}` leads back to itself, but it has no inputs. So nothing can get \
                         smaller, and it can never use itself"
                    ),
                );
            }
            let measure = body.measure.clone().or_else(|| match body.asked()[..] {
                [only] => Some(Measure::one(only)),
                _ => None,
            });
            let Some(measure) = measure else {
                let name = body.head.name;
                return fail(
                    "invalid",
                    body.entries[call.entry].span.clone(),
                    match call.from == call.to {
                        true => format!(
                            "`{name}` uses itself. Write `decreases ..` after its heading, \
                             with what gets smaller"
                        ),
                        false => format!(
                            "`{name}` and `{}` use each other. Write `decreases ..` after the \
                             heading of `{name}`, with what gets smaller",
                            bodies[call.to].head.name
                        ),
                    },
                );
            };
            measures.insert(call.from, measure);
        }
        let name = |at: usize| bodies[at].head.name;
        let links = calls.iter().map(|call| {
            let span = bodies[call.from].entries[call.entry].span.clone();
            (name(call.from), name(call.to), span)
        });
        let links: Vec<_> = links.collect();
        for call in &calls {
            let (body, line) = (&bodies[call.from], &bodies[call.from].entries[call.entry]);
            let (own, other) = (&measures[&call.from], &measures[&call.to]);
            if !own.same_shape(other) {
                return fail(
                    "invalid",
                    line.span.clone(),
                    format!(
                        "`{}` and `{}` use each other, so what `decreases` lists must have the \
                         same shape in each: the same number of levels, of the same kinds",
                        name(call.from),
                        name(call.to)
                    ),
                );
            }
            let params = &body.head.params;
            let given: Vec<_> = params.iter().map(Parameter::local).collect();
            let sizes = Sizes {
                args: call.call.args.as_deref().unwrap_or_default(),
                given: &given,
                kind: &|term| self.signature.kind(term, params),
                claim: None,
            };
            let known: Vec<_> = line.guard.iter().chain(&call.known).collect();
            let forms = &self.signature.forms;
            let table = ask(line.span.clone(), work, |work| {
                Core::sizes_under(forms, &known, &sizes, work)
            })?;
            let table: Vec<Vec<Relation>> = table
                .iter()
                .map(|row| row.iter().map(|cell| cell.relation).collect())
                .collect();
            if own.decreases(other, &table).is_some() {
                continue;
            }
            let mut message = unshown(&call.call.to_string());
            if call.from == call.to {
                let sized = (0..params.len()).filter(|&at| forms.is_kind(params[at].sort));
                message += &hint(params, &sized.collect::<Vec<_>>(), &table);
            } else {
                let way = circle(&links, name(call.from), name(call.to), |at| p.line_of(at));
                message += &format!(". They use each other: {way}");
            }
            return fail("invalid", line.span.clone(), message);
        }
        Ok(())
    }
}

fn ask<T>(
    span: Span,
    work: &mut usize,
    question: impl FnOnce(&mut usize) -> std::result::Result<T, caffeine_propagator::Exhausted>,
) -> Result<T> {
    let before = QUESTION.min(*work);
    let mut own = before;
    let answer = question(&mut own);
    *work -= before - own;
    match answer {
        Ok(answer) => Ok(answer),
        Err(_) => fail(
            "unsupported",
            span,
            "Too much work for this line. Divide the definition",
        ),
    }
}

impl<'a> Entry<'a> {
    // Everything that its own condition and its answer mention, each with
    // what is known there besides the headings and the condition.
    fn calls(&self, defined: &impl Fn(&str) -> bool) -> Vec<(&Term<'a>, Vec<Formula<'a>>)> {
        let mut found = vec![];
        self.own.iter().for_each(|part| part.terms(&mut found));
        if let Answer::Value(value) = &self.answer {
            value.terms(&mut found);
        }
        let mut found: Vec<_> = found.into_iter().map(|term| (term, vec![])).collect();
        if let Answer::Same(formula) = &self.answer {
            within(formula, &mut vec![], defined, &mut found);
        }
        found
    }
}

// Local derivation. In `A and B` the value of B matters only if A is true, in
// `A or B` only if A is false, and in `A implies B` only if A is true. So
// what B uses may count on that, once A has its value. To keep this from
// going in a circle, the parts that do not lead back get theirs first, and
// the others from left to right. Then each value rests on earlier ones.
fn within<'t, 'a>(
    formula: &'t Formula<'a>,
    known: &mut Vec<Formula<'a>>,
    defined: &impl Fn(&str) -> bool,
    out: &mut Vec<(&'t Term<'a>, Vec<Formula<'a>>)>,
) {
    let denied = |part: &Formula<'a>| Formula::Not(Box::new(part.clone()));
    // Each part, and what the others may count on once it has its value.
    let parts: Vec<_> = match formula {
        Formula::Atomic(_) | Formula::False => {
            let mut terms = vec![];
            formula.terms(&mut terms);
            out.extend(terms.into_iter().map(|term| (term, known.clone())));
            return;
        }
        Formula::Not(inner) => return within(inner, known, defined, out),
        Formula::And(parts) => parts.iter().map(|part| (part, part.clone())).collect(),
        Formula::Or(parts) => parts.iter().map(|part| (part, denied(part))).collect(),
        Formula::Implies(head, tail) => {
            vec![(&**head, (**head).clone()), (&**tail, denied(tail))]
        }
        Formula::Iff(left, right) => {
            within(left, known, defined, out);
            return within(right, known, defined, out);
        }
    };
    let uses = |part: &Formula<'a>| {
        let mut terms = vec![];
        part.terms(&mut terms);
        terms.iter().any(|term| defined(term.name))
    };
    let before = known.len();
    for (at, (part, _)) in parts.iter().enumerate() {
        let others = parts.iter().enumerate();
        let others = others.filter(|(i, other)| *i != at && (*i < at || !uses(other.0)));
        known.extend(others.map(|(_, other)| other.1.clone()));
        within(part, known, defined, out);
        known.truncate(before);
    }
}
