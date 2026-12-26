//! `proof valid f(a, b)` and `proof total f(a, b)`: that two steps of f agree
//! where both apply, and that they leave nothing out. The author writes the
//! proof, and what it has to show is said here, for the inputs of f. It is an
//! ordinary statement, but no text can cite it.
//! [KraussFunctionsTutorial] "Avoiding automatic pattern splitting": there
//! too the author owes one proof that the lines cover every input, and one for
//! each pair of lines. Local derivation: here it is one proof for all pairs,
//! and only for those that the checker does not see by itself.
//! Why the first is safe: nothing that it rests on leads back to f, by any
//! number of statements, proofs, steps of other functions, and proofs that
//! their steps agree. So all of that can be had first, in every model of the
//! rest, and there the steps give f its values. Where it stands in the file
//! makes no difference. The second is a service: an input without an answer
//! has some value that nobody knows. So nothing rests on it, and it may use f. But
//! who begins such a proof wants it, so all that uses f waits for its end.
use super::frame::put;
use super::*;
use crate::standing::Names;
use caffeine_language::read::{Item, all};
use std::collections::VecDeque;

/// A proof about the steps of a function, as its first line gives it.
pub(crate) struct Stated<'a> {
    name: &'a str,
    inputs: Vec<Parameter<'a>>,
    span: Span,
    /// Why it cannot count, whatever it says.
    wrong: Option<Diagnostic>,
}

/// One thing to show: a claim about every input for which the rest holds.
#[derive(Clone, PartialEq)]
pub(super) struct Part<'a> {
    pub guard: Vec<Formula<'a>>,
    pub claim: Formula<'a>,
}

impl<'a> Part<'a> {
    pub fn says(&self) -> Formula<'a> {
        let claim = self.claim.clone();
        match all(self.guard.clone()) {
            Some(guard) => Formula::Implies(Box::new(guard), Box::new(claim)),
            None => claim,
        }
    }
}

pub(super) fn whole<'a>(parts: &[Part<'a>]) -> Formula<'a> {
    let nothing = || Formula::Not(Box::new(Formula::False));
    all(parts.iter().map(Part::says).collect()).unwrap_or_else(nothing)
}

impl<'a> Program<'a> {
    /// Read the first line of a proof, if it is one about a function.
    pub(in crate::program) fn about_a_function(
        &mut self,
        p: &mut Reader<'a>,
        place: usize,
    ) -> Result<()> {
        let start = p.go(place);
        if !p.at_function_proof() {
            return Ok(());
        }
        p.expect("proof")?;
        let head = p.proof_head()?;
        let (name, of) = (head.name, head.of.expect("a function"));
        let span = p.through(start);
        let Some((&function, (known, _))) = self.inputs.get_key_value(of.function) else {
            if self.unread.is_some() {
                return Ok(());
            }
            let message = format!("No function or predicate has the name `{}`", of.function);
            return fail("invalid", span, message);
        };
        if of.inputs.len() != known.len() {
            let (own, given) = (known.len(), of.inputs.len());
            let message =
                format!("`{function}` has {own} inputs, and this line gives names to {given}");
            return fail("invalid", span, message);
        }
        if let Some((_, span)) = of.inputs.iter().find(|input| input.0 == "_") {
            return fail("invalid", span.clone(), "Give this input a name");
        }
        let given = of.inputs.into_iter().zip(known);
        let inputs: Vec<_> = given
            .map(|((name, span), input)| Parameter {
                name,
                span,
                sort: input.sort.clone(),
            })
            .collect();
        let stated = Stated {
            name,
            inputs,
            span,
            wrong: None,
        };
        self.book.signature.inputs(&stated.spec(whole(&[])))?;
        let span = stated.span.clone();
        if self.glue.insert((function, of.total), stated).is_some() {
            return fail("invalid", span, format!("There are two proofs of `{name}`"));
        }
        Ok(())
    }

    /// The name behind `proof`, and whether it is about a function. Then the
    /// checker has said what it has to show, or there is nothing.
    pub(in crate::program) fn proof_of(&self, p: &mut Reader<'a>) -> Result<(&'a str, bool)> {
        let start = p.here().start;
        let head = p.proof_head()?;
        let Some(of) = head.of else {
            return Ok((head.name, false));
        };
        let stated = self.glue.get(&(of.function, of.total));
        if let Some(wrong) = stated.and_then(|stated| stated.wrong.clone()) {
            return Err(wrong);
        }
        if !self.book.specs.contains_key(head.name) {
            let message = format!(
                "No `def spec` says what `{}` is, so there is nothing to show about its steps",
                of.function
            );
            return fail("invalid", p.through(start), message);
        }
        Ok((head.name, true))
    }

    /// Whether this is a proof about a function that has nothing to show. It is
    /// passed over: it may be from before a step was changed.
    pub(in crate::program) fn needless(&self, name: &str) -> bool {
        let mut all = self.book.meanings.values();
        all.any(|meaning| meaning.spare.contains(&name))
    }

    /// Make the statement of such a proof, if there is one. Nothing to show
    /// makes none.
    pub(super) fn state(
        &mut self,
        body: &Body<'a>,
        total: bool,
        parts: &[Part<'a>],
    ) -> Option<&'a str> {
        let stated = self.glue.get(&(body.name, total))?;
        if parts.is_empty() {
            return Some(stated.name);
        }
        let says = whole(parts).map(&mut |term| put(term, body, &stated.inputs));
        self.book.specs.insert(stated.name, stated.spec(says));
        Some(stated.name)
    }

    /// Nothing is smaller for a function whose steps do not use it. So the
    /// proof that they agree may not lead back to it at all.
    pub(super) fn without_circles(
        &mut self,
        p: &mut Reader<'a>,
        bodies: &[Body<'a>],
        work: &mut usize,
    ) {
        if self.glue.is_empty() {
            return;
        }
        let (mut items, mut found) = (BTreeMap::<_, Vec<_>>::new(), vec![]);
        for item in p.items_named() {
            items.entry(item.name).or_default().push(item);
        }
        for (&(function, total), stated) in &self.glue {
            let meaning = self.book.meanings.get(function);
            if total || meaning.is_none_or(|meaning| meaning.valid.is_empty()) {
                continue;
            }
            let behind = Behind {
                items: &items,
                program: self,
                bodies,
                function,
            };
            if let Some(message) = behind.circle(stated.name, work) {
                found.push((function, message));
            }
        }
        for (function, message) in found {
            let stated = self.glue.get_mut(&(function, false));
            let stated = stated.expect("it was just asked");
            stated.wrong = Some(Diagnostic {
                status: "invalid",
                span: stated.span.clone(),
                message,
            });
        }
    }

    /// For each proof that nothing is left out, all that uses its function, by
    /// however many steps. None if that is too much work.
    pub(super) fn who_uses(
        &self,
        p: &mut Reader<'a>,
        bodies: &[Body<'a>],
        work: &mut usize,
    ) -> Option<BTreeMap<&'a str, Names<'a>>> {
        let meanings = self.book.meanings.iter();
        let totals = meanings.filter_map(|(function, meaning)| Some((*function, meaning.total?)));
        let totals: Vec<_> = totals.collect();
        if totals.is_empty() {
            return Some(BTreeMap::new());
        }
        let mut items = BTreeMap::<_, Vec<_>>::new();
        for item in p.items_named() {
            items.entry(item.name).or_default().push(item);
        }
        let behind = Behind {
            items: &items,
            program: self,
            bodies,
            function: "",
        };
        let mut users = BTreeMap::<_, Names>::new();
        // Whoever uses a function wants what shows that it leaves nothing out.
        for &(function, total) in &totals {
            users.entry(total).or_default().insert(function);
        }
        for &name in items.keys() {
            for used in behind.next(name) {
                *work = work.checked_sub(1)?;
                users.entry(used).or_default().insert(name);
            }
        }
        let mut all = BTreeMap::new();
        for (function, total) in totals {
            let (mut seen, mut next) = (Names::from([function]), vec![function]);
            while let Some(name) = next.pop() {
                for &user in users.get(name).into_iter().flatten() {
                    *work = work.checked_sub(1)?;
                    if seen.insert(user) {
                        next.push(user);
                    }
                }
            }
            all.insert(total, seen);
        }
        Some(all)
    }
}

impl<'a> Stated<'a> {
    fn spec(&self, statement: Formula<'a>) -> Spec<'a> {
        let [span, head_span, statement_span, conclusion_span] =
            std::array::from_fn(|_| self.span.clone());
        Spec {
            name: self.name,
            params: self.inputs.clone(),
            statement,
            span,
            head_span,
            statement_span,
            conclusion_span,
        }
    }
}

// What a proof rests on. Every function that is named counts, wherever it
// stands, and every statement behind `by`. That is more than what the proofs
// use, and so nothing that they use is missed.
struct Behind<'s, 'a> {
    items: &'s BTreeMap<&'a str, Vec<Item<'a>>>,
    program: &'s Program<'a>,
    bodies: &'s [Body<'a>],
    function: &'a str,
}

impl<'a> Behind<'_, 'a> {
    // Where this leads in one step: also from a function to the specs that say
    // what it is, and to the proof that these agree.
    fn next(&self, name: &str) -> Vec<&'a str> {
        let own = self.items.get(name).into_iter().flatten();
        let words = own.flat_map(|item| {
            let functions = item.words.iter();
            let functions = functions.filter(|word| self.program.inputs.contains_key(**word));
            functions.chain(&item.cited).copied()
        });
        let own = self.bodies.iter().filter(|body| body.name == name);
        let steps = own.flat_map(|body| &body.entries).map(|line| line.spec);
        let meaning = self.program.book.meanings.get(name);
        let valid = meaning.into_iter().flat_map(|meaning| &meaning.valid);
        words.chain(steps).chain(valid.copied()).collect()
    }

    fn circle(&self, proof: &'a str, work: &mut usize) -> Option<String> {
        let mut from = BTreeMap::from([(proof, None)]);
        let mut next = VecDeque::from([proof]);
        while let Some(name) = next.pop_front() {
            if name == self.function {
                let way = std::iter::successors(Some(name), |name| from[name]);
                let way: Vec<_> = way.map(|name| format!("`{name}`")).collect();
                let chain: Vec<_> = way.into_iter().rev().collect();
                let chain = chain.join(", which leads to ").replacen(", which", "", 1);
                return Some(format!(
                    "That the steps of `{name}` agree must be proved without `{name}`, but {chain}"
                ));
            }
            for word in self.next(name) {
                *work = work.saturating_sub(1);
                if self.items.contains_key(word) && !from.contains_key(word) {
                    from.insert(word, Some(name));
                    next.push_back(word);
                }
            }
        }
        None
    }
}
