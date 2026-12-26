//! What to tell an author whose steps do not visibly fit together: where to
//! look, and what to prove if they do.
use super::glue::Named;
use super::lines::conditions;
use super::*;
use caffeine_language::read::all;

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

// What the names in some lines stand for.
#[derive(Default)]
struct Shorts<'a> {
    of: BTreeMap<&'a str, Term<'a>>,
    clash: bool,
}

impl<'a> Shorts<'a> {
    fn read(&mut self, term: &Term<'a>) {
        let Some(short) = term.short else {
            return term.args.iter().flatten().for_each(|arg| self.read(arg));
        };
        let others = self.of.iter();
        let mut others = others.filter(|(name, own)| (**name == short) != (*own == term));
        self.clash |= others.next().is_some();
        self.of.insert(short, term.clone());
    }

    // The same term in these names, and an input by its form if it has one.
    fn say(&self, term: &Term<'a>, shapes: &BTreeMap<&'a str, &Term<'a>>) -> Term<'a> {
        let shape = shapes.get(term.name).filter(|_| term.args.is_none());
        let known = self.of.iter().find(|(_, own)| *own == term);
        let mut shown = shape.map_or(term, |shape| shape).clone();
        shown.short = None;
        if let (None, Some((name, _))) = (shape, known) {
            shown.short = Some(name);
            return shown;
        }
        let args = shown.args.iter().flatten();
        let args = args.map(|arg| self.say(arg, shapes)).collect();
        shown.args = shown.args.is_some().then_some(args);
        shown
    }
}

fn at(function: &str, args: Vec<String>, tests: Vec<Formula>) -> String {
    let call = match args.is_empty() {
        true => format!("`{function}`"),
        false => format!("`{function}({})`", args.join(", ")),
    };
    match all(tests) {
        Some(tests) => format!("{call} where `{tests}`"),
        None => call,
    }
}

// The same term with the inputs of the function by name.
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

impl<'a> Program<'a> {
    /// Where two lines meet, and what to do about it.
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
        let place = self.meeting(body, lines);
        let denied = Formula::Not(Box::new(claim.clone()));
        let known: Vec<_> = both.iter().collect();
        let never = ask(&lines[1].span, work, |work| {
            Core::follows(forms, &known, &denied, work)
        });
        let never = never.unwrap_or(false);
        if never && !doubtful(&guard) {
            return format!("They differ at {place}. Say in one of them when it applies");
        }
        let (look, case, claim) = match never {
            true => (
                format!(
                    "They would differ at {place}. If that can happen, say in one of them when it \
                     applies"
                ),
                "If it never does",
                Formula::False,
            ),
            false => (
                format!(
                    "Look at {place}. If the answers differ there, say in one of them when it \
                     applies"
                ),
                "If they are the same",
                claim,
            ),
        };
        if body.leads_back {
            return format!(
                "{look}. {case}, that needs a proof, and for a function that uses itself none can \
                 be given yet"
            );
        }
        let name = match lines.map(|line| line.spec) {
            [one, two] if one != two => {
                let (first, rest) = two.split_at(two.chars().next().map_or(0, char::len_utf8));
                format!("{one}And{}{rest}", first.to_uppercase())
            }
            _ => format!("{}Agrees", body.name),
        };
        let show = self.to_show(body, named, name, guard, claim);
        match show.is_empty() {
            true => look,
            false => format!("{look}. {case}, {show}"),
        }
    }

    // The input where both lines apply, as `insert(n, Put(m, r))` where
    // `Le(n, m) and Le(m, n)`, in the words of the lines if these fit together.
    fn meeting(&self, body: &Body<'a>, lines: [&Entry<'a>; 2]) -> String {
        let forms = &self.book.signature.forms;
        let guards: Vec<_> = lines.iter().map(|line| &line.guard).collect();
        let (mut shapes, mut rest) = (BTreeMap::new(), vec![]);
        let mut same = true;
        for test in guards.iter().flat_map(|guard| conditions(guard)) {
            match test {
                Formula::Atomic(Atom::Equal(value, form))
                    if value.args.is_none() && forms.of(form).is_some() =>
                {
                    same &= *shapes.entry(value.name).or_insert(form) == form;
                }
                _ if rest.contains(test) => (),
                _ => rest.push(test.clone()),
            }
        }
        // One name for each part, and one part for each name.
        let mut names = Shorts::default();
        shapes.values().for_each(|form| names.read(form));
        for part in rest
            .iter()
            .chain(lines.iter().filter_map(|line| match &line.answer {
                Answer::Same(formula) => Some(formula),
                _ => None,
            }))
        {
            part.map(&mut |term| {
                names.read(term);
                term.clone()
            });
        }
        for line in lines {
            if let Answer::Value(value) = &line.answer {
                names.read(value);
            }
        }
        // `input 2` has no name in the file.
        let mut nameless = false;
        for test in &rest {
            test.map(&mut |term| {
                nameless |= names.say(term, &shapes).to_string().contains("input ");
                term.clone()
            });
        }
        if same && !names.clash && !nameless {
            let args = body.params.iter().map(|input| {
                let shown = names.say(&input.local(), &shapes);
                match shown.short.is_none() && shown.args.is_none() {
                    true => "_".to_owned(),
                    false => shown.to_string(),
                }
            });
            let rest = rest.iter();
            let rest = rest.map(|test| test.map(&mut |term| names.say(term, &shapes)));
            return at(body.name, args.collect(), rest.collect());
        }
        let Some(inputs) = self.inputs_named(body) else {
            return format!("some `{}(..)`", body.name);
        };
        let args = inputs.iter().map(|input| input.name.to_owned()).collect();
        let both: Vec<_> = guards.into_iter().flatten().cloned().collect();
        let guard = plain(forms, &both).into_iter();
        let guard = guard.map(|test| test.map(&mut |term| put(term, body, &inputs)));
        at(body.name, args, guard.collect())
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
        let show = self.to_show(body, named, format!("{}Whole", body.name), guard, claim);
        match show.is_empty() {
            true => show,
            false => format!(". Or, if one of them always applies, {show}"),
        }
    }

    // The inputs of a function. Those without a name get one that is free.
    fn inputs_named(&self, body: &Body<'a>) -> Option<Vec<Parameter<'a>>> {
        const LETTERS: [&str; 12] = ["a", "b", "c", "d", "e", "g", "h", "i", "j", "k", "m", "n"];
        let mut inputs = self.inputs[body.name].0.clone();
        for at in 0..inputs.len() {
            if inputs[at].name == "_" {
                let mut free = LETTERS.iter().filter(|letter| {
                    let taken = self.book.signature.taken(letter);
                    !taken && inputs.iter().all(|input| input.name != **letter)
                });
                inputs[at].name = free.next()?;
            }
        }
        Some(inputs)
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
        let (signature, function) = (&self.book.signature, body.name);
        let Some(inputs) = self.inputs_named(body).filter(|_| !body.leads_back) else {
            return String::new();
        };
        while signature.taken(&name) {
            name.push('2');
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
            "prove `spec {name}{typed} {{ {says} }}` and name it on the line of `{function}`: \
             `{head} by {}{name}{given}`",
            named.text
        )
    }
}
