//! Whether a definition that uses itself comes to an end.
use super::*;

impl<'a> Book<'a> {
    // Local derivation. A definition that uses itself, or one that leads back
    // to it, must do so at smaller values, supposing what its line supposes.
    // In that question the values of the function are unknown, so whatever
    // they are, a line that applies looks only at smaller values. Then one
    // function that fits all lines can be built from below.
    pub(super) fn shrink(
        &self,
        p: &Reader<'a>,
        bodies: &[Body<'a>],
        work: &mut usize,
    ) -> Result<()> {
        let calls = calls_back(bodies, work);
        let measures = measures(bodies, &calls)?;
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

// The uses that lead back to where they stand.
fn calls_back<'a>(bodies: &[Body<'a>], work: &mut usize) -> Vec<Call<'a>> {
    let number = |name: &str| bodies.iter().position(|body| body.head.name == name);
    let mut leads: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); bodies.len()];
    for (from, body) in bodies.iter().enumerate() {
        let calls = body.entries.iter().flat_map(|line| line.calls(&|_| true));
        leads[from].extend(calls.filter_map(|(call, _)| number(call.name)));
    }
    for middle in 0..leads.len() {
        let further = leads[middle].clone();
        for own in leads.iter_mut().filter(|own| own.contains(&middle)) {
            own.extend(&further);
            *work = work.saturating_sub(further.len());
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
    calls
}

// What gets smaller in each definition that leads back to itself.
fn measures(bodies: &[Body], calls: &[Call]) -> Result<BTreeMap<usize, Measure>> {
    let mut measures = BTreeMap::new();
    for call in calls {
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
    Ok(measures)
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
