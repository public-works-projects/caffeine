//! Whether a definition that uses itself comes to an end.
use super::lines::conditions;
use super::*;
use crate::reach::reached;
use caffeine_propagator::Size;

// How the inputs of a use compare with those given, one row for each.
type Sized = Vec<Vec<Relation>>;

impl<'a> Program<'a> {
    // Local derivation. A definition that uses itself, or one that leads back
    // to it, must do so at smaller values, supposing what its line supposes.
    // In that question the values of the function are unknown, so whatever
    // they are, a line that applies looks only at smaller values. Then one
    // function that fits all lines can be built from below.
    pub(super) fn shrink(
        &self,
        p: &Reader<'a>,
        bodies: &[Body<'a>],
        calls: &[Call<'a>],
        work: &mut usize,
    ) -> Result<()> {
        let measures = self.measures(bodies, calls, work)?;
        let name = |at: usize| bodies[at].name;
        let links = calls.iter().map(|call| {
            let span = bodies[call.from].entries[call.entry].span.clone();
            (name(call.from), name(call.to), span)
        });
        let links: Vec<_> = links.collect();
        for call in calls {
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
            let table = self.compared(body, call, work)?;
            if own.decreases(other, &table).is_some() {
                continue;
            }
            let mut message = unshown(&call.call.to_string());
            if call.from == call.to {
                message += &self.hint(body, &table);
            } else {
                let way = circle(&links, name(call.from), name(call.to), |at| p.line_of(at));
                message += &format!(". They use each other: {way}");
            }
            return fail("invalid", line.span.clone(), message);
        }
        Ok(())
    }

    fn compared(&self, body: &Body<'a>, call: &Call<'a>, work: &mut usize) -> Result<Sized> {
        let line = &body.entries[call.entry];
        let given: Vec<_> = body.params.iter().map(Parameter::local).collect();
        let signature = &self.book.signature;
        let sizes = Sizes {
            args: call.call.args.as_deref().unwrap_or_default(),
            given: &given,
            kind: &|term| signature.kind(term, &body.params),
            claim: None,
        };
        let known: Vec<_> = line.guard.iter().chain(&call.known).collect();
        let table = ask(&line.span, work, |work| {
            Core::sizes_under(&signature.forms, &known, &sizes, work)
        })?;
        let row = |row: &Vec<_>| row.iter().map(|cell: &Size| cell.relation).collect();
        Ok(table.iter().map(row).collect())
    }

    // The inputs whose sizes can be compared.
    fn sized(&self, body: &Body<'a>) -> Vec<usize> {
        let sized = |at: &usize| self.book.signature.forms.is_kind(body.params[*at].sort);
        (0..body.params.len()).filter(sized).collect()
    }

    // The hint names the inputs, so it gives a name to one that has none.
    fn hint(&self, body: &Body<'a>, table: &Sized) -> String {
        const LETTERS: [&str; 6] = ["a", "b", "c", "d", "e", "f"];
        let mut params = self.inputs[body.name].0.clone();
        let mut named = true;
        for (at, param) in params
            .iter_mut()
            .enumerate()
            .filter(|one| one.1.name == "_")
        {
            named = false;
            param.name = LETTERS.get(at).unwrap_or(&"g");
        }
        let mut hint = hint(&params, &self.sized(body), table);
        if !hint.is_empty() && !named {
            hint += &format!(", once `{}` gives its inputs names", body.name);
        }
        hint
    }

    // What gets smaller in each definition that leads back to itself: what its
    // own line says, or the first input that alone gets smaller in every use,
    // or the only one whose form is asked for.
    fn measures(
        &self,
        bodies: &[Body<'a>],
        calls: &[Call<'a>],
        work: &mut usize,
    ) -> Result<BTreeMap<usize, Measure>> {
        let mut measures = BTreeMap::new();
        for call in calls {
            if measures.contains_key(&call.from) {
                continue;
            }
            let body = &bodies[call.from];
            let (name, span) = (body.name, body.entries[call.entry].span.clone());
            if body.params.is_empty() {
                let message = format!(
                    "`{name}` leads back to itself, but it has no inputs. So nothing can get \
                     smaller, and it can never use itself"
                );
                return fail("invalid", span, message);
            }
            let own: Vec<_> = calls.iter().filter(|one| one.from == call.from).collect();
            let alone = own.iter().all(|one| one.to == one.from);
            let measure = match &body.measure {
                Some(measure) => Some(measure.clone()),
                None if alone => self.one_input(body, &own, work),
                None => None,
            };
            let Some(measure) = measure.or_else(|| self.only_asked(body)) else {
                let uses = match call.from == call.to {
                    true => format!("`{name}` uses itself"),
                    false => format!("`{name}` and `{}` use each other", bodies[call.to].name),
                };
                let line = match self.inputs[name].0.iter().any(|input| input.name == "_") {
                    true => format!("Name the inputs of `{name}` on its own line, with"),
                    false => format!("Say on the line of `{name}`"),
                };
                let message =
                    format!("{uses}. {line} what gets smaller: `{name}(a: ..) .. decreases a`");
                return fail("invalid", span, message);
            };
            measures.insert(call.from, measure);
        }
        Ok(measures)
    }

    fn one_input(&self, body: &Body<'a>, own: &[&Call<'a>], work: &mut usize) -> Option<Measure> {
        let tables = own.iter().map(|call| self.compared(body, call, work).ok());
        let tables: Vec<_> = tables.collect::<Option<_>>()?;
        let mut each = self.sized(body).into_iter().map(Measure::one);
        each.find(|one| {
            tables
                .iter()
                .all(|table| one.decreases(one, table).is_some())
        })
    }

    fn only_asked(&self, body: &Body<'a>) -> Option<Measure> {
        let forms = &self.book.signature.forms;
        let guards = body.entries.iter().flat_map(|line| conditions(&line.guard));
        let asked = guards.filter_map(|test| match test {
            Formula::Atomic(Atom::Equal(value, form) | Atom::Is(value, form)) => forms
                .of(form)
                .and(value.args.is_none().then_some(value.name)),
            _ => None,
        });
        let asked: BTreeSet<_> = asked.collect();
        let at = |name| body.params.iter().position(|param| param.name == name);
        match asked.into_iter().collect::<Vec<_>>()[..] {
            [only] => at(only).map(Measure::one),
            _ => None,
        }
    }
}

// The uses that lead back to where they stand.
// None if there are too many of them.
pub(super) fn calls_back<'a>(bodies: &[Body<'a>], work: &mut usize) -> Option<Vec<Call<'a>>> {
    let number = |name: &str| bodies.iter().position(|body| body.name == name);
    let mut leads: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); bodies.len()];
    for (from, body) in bodies.iter().enumerate() {
        let calls = body.entries.iter().flat_map(|line| line.calls(&|_| true));
        leads[from].extend(calls.filter_map(|(call, _)| number(call.name)));
    }
    let links = leads.iter().enumerate();
    let links = links.flat_map(|(from, own)| own.iter().map(move |&to| (from, to)));
    let leads = reached(links, work)?;
    let mut calls = vec![];
    for (from, body) in bodies.iter().enumerate() {
        // Those that lead back. All others have their values already.
        let back = |name: &str| {
            number(name).filter(|to| leads.get(to).is_some_and(|own| own.contains(&from)))
        };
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
    Some(calls)
}

impl<'a> Entry<'a> {
    // Everything that its own condition and its answer mention, each with
    // what is known there besides its conditions.
    fn calls(&self, defined: &impl Fn(&str) -> bool) -> Vec<(&Term<'a>, Vec<Formula<'a>>)> {
        let mut found = vec![];
        self.guard.iter().for_each(|part| part.terms(&mut found));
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
