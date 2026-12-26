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
use super::lines::{Meant, conditions, moved};
use super::*;
use crate::program::statements::NO_STEPS;
use caffeine_language::check::arity;
use caffeine_language::read::all;
use std::collections::VecDeque;

/// What the line of one function names.
#[derive(Default)]
pub(super) struct Named<'a> {
    /// What the proofs say, in terms of its inputs.
    pub facts: Vec<Formula<'a>>,
    pub specs: BTreeSet<&'a str>,
    // As written.
    text: String,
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

// The same conditions, without names that only a left side gives.
fn plain<'a>(forms: &Forms<'a>, guard: &[Formula<'a>]) -> Vec<Formula<'a>> {
    fn heading<'a>(
        forms: &Forms<'a>,
        value: &Term<'a>,
        form: &Term<'a>,
        out: &mut Vec<Formula<'a>>,
    ) {
        let own = forms.of(form).expect("a form");
        let whole = Forms::whole(own, value);
        out.push(Formula::Atomic(Atom::Is(value.clone(), whole)));
        for (arg, part) in form.args.iter().flatten().zip(&own.parts) {
            let part = value.part(part.0);
            if forms.of(arg).is_some() {
                heading(forms, &part, arg, out);
            } else if *arg != part {
                out.push(Formula::Atomic(Atom::Equal(part, arg.clone())));
            }
        }
    }
    let mut all = vec![];
    for test in conditions(guard) {
        match test {
            Formula::Atomic(Atom::Equal(value, form))
                if forms.of(form).is_some() && forms.of(value).is_none() =>
            {
                heading(forms, value, form, &mut all);
            }
            _ => all.push(test.clone()),
        }
    }
    let mut once: Vec<Formula> = vec![];
    for test in all {
        if !once.contains(&test) {
            once.push(test);
        }
    }
    once
}

// What only asks for a form is never in doubt.
fn doubtful(guard: &[Formula]) -> bool {
    let sure = |test: &Formula| matches!(test, Formula::Atomic(Atom::Is(..)));
    !guard.iter().all(sure)
}

impl<'a> Program<'a> {
    /// What to prove so that these two lines fit together, as advice.
    pub(super) fn overlap(
        &self,
        body: &Body<'a>,
        named: &Named<'a>,
        lines: [&Entry<'a>; 2],
        claim: Formula<'a>,
        work: &mut usize,
    ) -> String {
        let forms = &self.book.signature.forms;
        let both: Vec<_> = lines.iter().flat_map(|line| line.guard.clone()).collect();
        let guard = plain(forms, &both);
        // Then no input can have both.
        let denied = Formula::Not(Box::new(claim.clone()));
        let known: Vec<_> = both.iter().collect();
        let never = ask(&lines[1].span, work, |work| {
            Core::follows(forms, &known, &denied, work)
        });
        let claim = match never.unwrap_or(false) {
            true if !doubtful(&guard) => return String::new(),
            true => Formula::False,
            false => claim,
        };
        let name = match lines.map(|line| line.spec) {
            [one, two] if one != two => {
                let (first, rest) = two.split_at(two.chars().next().map_or(0, char::len_utf8));
                format!("{one}And{}{rest}", first.to_uppercase())
            }
            _ => format!("{}Agrees", body.name),
        };
        self.to_show(body, named, name, guard, claim)
    }

    /// What to prove so that the lines leave nothing out here.
    pub(super) fn uncovered(
        &self,
        body: &Body<'a>,
        named: &Named<'a>,
        (known, near): (&[Formula<'a>], &[Vec<Formula<'a>>]),
        work: &mut usize,
    ) -> String {
        let forms = &self.book.signature.forms;
        let mut guard = plain(forms, known);
        guard.retain(|test| !doubtful(std::slice::from_ref(test)));
        let mut some = vec![];
        for line in near {
            let mut line = plain(forms, line);
            line.retain(|test| !guard.contains(test));
            some.extend(all(line).filter(|line| !some.contains(line)));
        }
        let claim = match some.len() {
            0 => return String::new(),
            1 => some.remove(0),
            _ => Formula::Or(some),
        };
        // Then the case is surely left out.
        let all: Vec<_> = guard.iter().chain([&claim]).collect();
        let never = ask(&body.entries[0].span, work, |work| {
            Core::follows(forms, &all, &Formula::False, work)
        });
        if never.unwrap_or(false) {
            return String::new();
        }
        self.to_show(body, named, format!("{}Whole", body.name), guard, claim)
    }

    // A spec to copy, and the line of the function that names it. Nothing for
    // a function whose steps lead back to it.
    fn to_show(
        &self,
        body: &Body<'a>,
        named: &Named<'a>,
        mut name: String,
        guard: Vec<Formula<'a>>,
        claim: Formula<'a>,
    ) -> String {
        const LETTERS: [&str; 12] = ["a", "b", "c", "d", "e", "g", "h", "i", "j", "k", "m", "n"];
        let signature = &self.book.signature;
        let (function, mut inputs) = (body.name, self.inputs[body.name].0.clone());
        if body.leads_back {
            return String::new();
        }
        for at in 0..inputs.len() {
            if inputs[at].name == "_" {
                let mut free = LETTERS.iter().filter(|letter| {
                    !signature.taken(letter) && inputs.iter().all(|input| input.name != **letter)
                });
                let Some(letter) = free.next() else {
                    return String::new();
                };
                inputs[at].name = letter;
            }
        }
        while signature.taken(&name) {
            name.push('2');
        }
        fn put<'a>(term: &Term<'a>, body: &Body<'a>, inputs: &[Parameter<'a>]) -> Term<'a> {
            let args = term.args.as_ref();
            let input = body.params.iter().position(|one| one.name == term.name);
            Term {
                name: match (args, input) {
                    (None, Some(at)) => inputs[at].name,
                    _ => term.name,
                },
                args: args.map(|args| args.iter().map(|arg| put(arg, body, inputs)).collect()),
                short: None,
            }
        }
        let says = match all(guard) {
            Some(guard) => Formula::Implies(Box::new(guard), Box::new(claim)),
            None => claim,
        };
        let says = says.map(&mut |term| put(term, body, &inputs));
        let list = |each: &dyn Fn(&Parameter<'a>) -> String| match inputs.is_empty() {
            true => String::new(),
            false => format!(
                "({})",
                inputs.iter().map(each).collect::<Vec<_>>().join(", ")
            ),
        };
        let typed = list(&|input| format!("{}: {}", input.name, input.sort));
        let given = list(&|input| input.name.to_owned());
        let head = match signature.symbols[function].output {
            Some(output) => format!("function {function}{typed} -> {output}"),
            None => format!("predicate {function}{typed}"),
        };
        format!(
            ". Or prove `spec {name}{typed} {{ {says} }}` and name it on the line of `{function}`: \
             `{head} by {}{name}{given}`",
            named.text
        )
    }
}
