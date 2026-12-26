//! The proofs that an author names on the line of a function: that two of its
//! steps agree where both apply, or that they leave nothing out. They are
//! read as facts about its inputs, beside the conditions of its lines.
//! [KraussFunctionsTutorial] "Avoiding automatic pattern splitting": there
//! too the author owes one proof that the lines cover every input, and one for
//! each pair of lines. Local derivation: here these are ordinary statements,
//! asked for only where the checker cannot tell by itself.
//! Why that is safe: nothing that they rest on leads back to the function,
//! by any number of statements, proofs, steps of other functions, and proofs
//! that these name. So all of that can be had first, in every model of the
//! rest, and there the steps give the new function its values. Where it stands
//! in the file makes no difference.
use super::lines::{Meant, moved};
use super::*;
use crate::program::statements::NO_STEPS;
use caffeine_language::check::arity;
use std::collections::VecDeque;

/// What the line of one function names.
#[derive(Default)]
pub(super) struct Named<'a> {
    /// What the proofs say, in terms of its inputs.
    pub facts: Vec<Formula<'a>>,
    pub specs: BTreeSet<&'a str>,
    /// As written.
    pub text: String,
}

impl<'a> Program<'a> {
    /// The named proofs of each function.
    pub(super) fn glued(
        &self,
        p: &mut Reader<'a>,
        bodies: &[Body<'a>],
        work: &mut usize,
    ) -> Result<Vec<Named<'a>>> {
        let mut all: Vec<_> = bodies.iter().map(|_| Named::default()).collect();
        if self.glue.is_empty() {
            return Ok(all);
        }
        let mut items = BTreeMap::<_, Vec<_>>::new();
        for (name, words) in p.items_named() {
            items.entry(name).or_default().push(words);
        }
        for (&function, &place) in &self.glue {
            p.go(place);
            p.short.clear();
            let first = p.here();
            let named = p.named_proofs()?;
            let Some(at) = bodies.iter().position(|body| body.name == function) else {
                if self.unread.is_some() {
                    continue;
                }
                return fail("invalid", first, NO_STEPS);
            };
            if bodies[at].leads_back {
                let message = format!(
                    "The steps of `{function}` lead back to it. Proofs named after `by` are not \
                     yet possible for such a function"
                );
                return fail("unsupported", first, message);
            }
            let mut fuel = 65536;
            for (proof, span) in &named {
                let fact = self.fact(function, proof, span, &mut fuel)?;
                all[at].facts.push(fact);
                all[at].specs.insert(proof.name);
                all[at].text += &format!("{proof}, ");
                let behind = Behind {
                    items: &items,
                    bodies,
                    function,
                };
                behind.ask(proof.name, span, work)?;
            }
        }
        Ok(all)
    }

    // What this proof says at the values given to it.
    fn fact(
        &self,
        function: &str,
        proof: &Term<'a>,
        span: &Span,
        fuel: &mut usize,
    ) -> Result<Formula<'a>> {
        let Some(spec) = self.book.specs.get(proof.name) else {
            let message = format!("No spec has the name `{}`", proof.name);
            return fail("invalid", span.clone(), message);
        };
        let args = proof.args.as_deref().unwrap_or_default();
        arity(proof, args.len(), spec.params.len(), span)?;
        let inputs = &self.inputs[function].0;
        let mut known = inputs.clone();
        known.retain(|input| input.name != "_");
        let named = inputs.iter().enumerate();
        let meant: Meant = named
            .map(|(at, input)| (input.name, place(at, inputs)))
            .collect();
        let mut values = vec![];
        for (param, arg) in spec.params.iter().zip(args) {
            let signature = &self.book.signature;
            signature.check(arg, &known, Some(param.sort), span)?;
            values.push(moved(arg, &meant, &mut None));
        }
        let names = spec.params.iter().map(|param| param.name);
        let values = names.zip(&values).collect();
        spec.statement.instantiate(&values, fuel, span)
    }
}

// What a named proof rests on. Every word counts, wherever it stands: that is
// more than what the proofs use, and so nothing that they use is missed.
struct Behind<'s, 'a> {
    // The words of all that has this name.
    items: &'s BTreeMap<&'a str, Vec<Vec<&'a str>>>,
    bodies: &'s [Body<'a>],
    function: &'a str,
}

impl<'a> Behind<'_, 'a> {
    // The specs that say what this function is.
    fn steps(&self, name: &str) -> impl Iterator<Item = &'a str> {
        let own = self.bodies.iter().filter(move |body| body.name == name);
        own.flat_map(|body| &body.entries).map(|line| line.spec)
    }

    /// Nothing is smaller for a function whose steps do not use it. So its
    /// proofs may not lead back to it at all.
    fn ask(&self, proof: &'a str, span: &Span, work: &mut usize) -> Result<()> {
        let mut from = BTreeMap::from([(proof, None)]);
        let mut next = VecDeque::from([proof]);
        while let Some(name) = next.pop_front() {
            if name == self.function {
                let way = std::iter::successors(Some(name), |name| from[name]);
                let way: Vec<_> = way.map(|name| format!("`{name}`")).collect();
                let chain: Vec<_> = way.into_iter().rev().collect();
                let chain = chain.join(", which leads to ").replacen(", which", "", 1);
                let message = format!(
                    "What shows that the steps of `{name}` fit together must be proved without \
                     `{name}`, but {chain}"
                );
                return fail("invalid", span.clone(), message);
            }
            let words = self.items.get(name).into_iter().flatten().flatten();
            for word in words.copied().chain(self.steps(name)) {
                *work = work.saturating_sub(1);
                if self.items.contains_key(word) && !from.contains_key(word) {
                    from.insert(word, Some(name));
                    next.push_back(word);
                }
            }
        }
        Ok(())
    }
}
