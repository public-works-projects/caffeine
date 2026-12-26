//! What to tell an author whose steps do not visibly fit together: where to
//! look, and what to prove if they do.
use super::agree::Met;
use super::frame::{doubtful, plain, put};
use super::glue::Part;
use super::lines::conditions;
use super::*;
use caffeine_language::read::all;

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

    // The same term in these names, and an input by its form if it has one. A
    // part that has no name in the lines is `nameless`.
    fn say(
        &self,
        term: &Term<'a>,
        shapes: &BTreeMap<&'a str, &Term<'a>>,
        forms: &Forms<'a>,
        nameless: &mut bool,
    ) -> Term<'a> {
        let shape = shapes.get(term.name.text()).filter(|_| term.args.is_none());
        let known = self.of.iter().find(|(_, own)| *own == term);
        let mut shown = shape.map_or(term, |shape| shape).clone();
        shown.short = None;
        if let (None, Some((name, _))) = (shape, known) {
            shown.short = Some(name);
            return shown;
        }
        // It would be a part of a value that is itself shown by its parts.
        if term.args.is_some() && forms.is_part(term.name.text()) {
            *nameless = true;
            return shown;
        }
        let args = shown.args.iter().flatten();
        let args = args.map(|arg| self.say(arg, shapes, forms, nameless));
        let args = args.collect();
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

impl<'a> Program<'a> {
    /// Where two lines meet, and what to do about it. `owed` is all that is to
    /// be shown about this function.
    pub(super) fn overlap(
        &self,
        body: &Body<'a>,
        lines: [&Entry<'a>; 2],
        met: &Met<'a>,
        owed: &[Part<'a>],
    ) -> String {
        let place = self.meeting(body, lines);
        if met.never && !doubtful(&met.part.guard) {
            return format!("They differ at {place}. Say in one of them when it applies");
        }
        let (look, case) = match met.never {
            true => (
                format!("They would differ at {place}. If that can happen,"),
                "If it never does,",
            ),
            false => (
                format!("Look at {place}. If the answers differ there,"),
                "If they are the same,",
            ),
        };
        let look = format!("{look} say in one of them when it applies");
        if body.leads_back {
            return format!(
                "{look}. {case} that needs a proof, and for a function that uses itself none can \
                 be given yet"
            );
        }
        match self.frame(body, owed) {
            frame if frame.is_empty() => look,
            frame => format!("{look}. {case} prove it:{frame}"),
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
                    same &= *shapes.entry(value.name.text()).or_insert(form) == form;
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
        // Without a name for a part, or for an input that is asked about.
        let mut nameless = false;
        let mut say = |term: &Term<'a>| names.say(term, &shapes, forms, &mut nameless);
        let shown = body.params.iter().map(|input| say(&input.local()));
        let shown: Vec<_> = shown.collect();
        let rest_said: Vec<_> = rest.iter().map(|test| test.map(&mut say)).collect();
        nameless |= rest_said
            .iter()
            .any(|test| test.to_string().contains("input "));
        if same && !names.clash && !nameless {
            let args =
                shown.iter().map(
                    |shown| match shown.short.is_none() && shown.args.is_none() {
                        true => "_".to_owned(),
                        false => shown.to_string(),
                    },
                );
            return at(body.name, args.collect(), rest_said);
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
}
