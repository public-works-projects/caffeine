//! How a gap is called: `max(_, _)` if `not Le(a, b) and not Le(b, a)`, or
//! where none of some steps applies. Every gap has one line.
use super::frame::LETTERS;
use super::gaps::{Gap, Search};
use super::lines::conditions;
use super::*;
use caffeine_language::read::all;

// How long conditions may be that are written out. For longer ones the steps
// are named that have them.
const SHORT: usize = 60;
// How many conditions of a case are tried without.
const TESTS: usize = 12;

// What the values of a pattern are called.
struct Names<'a> {
    // By the steps that may apply there.
    given: Vec<(Term<'a>, &'a str)>,
    // In the text so far.
    used: Vec<(Term<'a>, &'a str)>,
    // Whether there was no name for some value.
    lacking: bool,
}

impl<'a> Names<'a> {
    fn of(gap: &Gap<'_, 'a>) -> Self {
        fn read<'a>(term: &Term<'a>, given: &mut Vec<(Term<'a>, &'a str)>) {
            given.extend(term.short.map(|name| (term.long(&|_| false), name)));
            term.args.iter().flatten().for_each(|arg| read(arg, given));
        }
        let mut given = vec![];
        for test in gap.near.iter().flat_map(|line| &line.guard) {
            test.map(&mut |term| {
                read(term, &mut given);
                term.clone()
            });
        }
        Self {
            given,
            used: vec![],
            lacking: false,
        }
    }
}

fn not<'a>(test: &Formula<'a>) -> Formula<'a> {
    match test {
        Formula::Not(inner) => (**inner).clone(),
        _ => Formula::Not(Box::new(test.clone())),
    }
}

impl<'a> Search<'_, 'a> {
    /// All gaps by name, and then those that are perhaps none.
    pub fn named(&mut self, work: &mut usize) -> (Vec<String>, Vec<String>) {
        let (mut sure, mut unsure) = (vec![], vec![]);
        for mut gap in std::mem::take(&mut self.found) {
            self.known.clone_from(&gap.forms);
            gap.near.retain(|line| {
                let all = self.known.iter().chain(&line.guard);
                !self.exclude(all, work)
            });
            let mut names = Names::of(&gap);
            let rest = self.rest(&gap, &mut names, work);
            let text = self.place(&names) + &rest;
            match gap.case {
                Some(_) => sure.push(text),
                None => unsure.push(text),
            }
        }
        self.known.clear();
        (sure, unsure)
    }

    // Which of the inputs of these forms are left out.
    fn rest(&mut self, gap: &Gap<'_, 'a>, names: &mut Names<'a>, work: &mut usize) -> String {
        if gap.near.is_empty() {
            return String::new();
        }
        let tests = self.whole_case(gap, work);
        let tests = tests.or_else(|| self.denials(gap, work));
        if let Some(tests) = tests {
            let words: Vec<_> = tests.iter().map(|test| self.test(test, names)).collect();
            let text = words.join(" and ");
            if text.chars().count() <= SHORT && !names.lacking {
                return format!(" if `{text}`{}", self.unless(tests.iter()));
            }
            names.used.clear();
        }
        let mut steps: Vec<_> = gap.near.iter().map(|line| line.spec).collect();
        let mut seen = BTreeSet::new();
        steps.retain(|step| seen.insert(*step));
        let unless = self.unless(gap.near.iter().flat_map(|line| &line.guard));
        match steps[..] {
            [step] => format!(" where `{step}` does not apply{unless}"),
            _ => format!(" where none of `{}` applies{unless}", steps.join("`, `")),
        }
    }

    // The value of a function is taken to be unknown in a condition. Where
    // steps say what it is, the condition may never come about.
    fn unless<'t>(&self, mut tests: impl Iterator<Item = &'t Formula<'a>>) -> String
    where
        'a: 't,
    {
        let defined = tests.any(|test| {
            let mut terms = vec![];
            test.terms(&mut terms);
            terms
                .iter()
                .any(|term| self.defined.contains(term.name.text()))
        });
        if !defined {
            return String::new();
        }
        let name = self.body.name;
        let given = match self.inputs.as_deref() {
            Some([]) => String::new(),
            Some(inputs) => format!("({})", inputs.join(", ")),
            None => "(..)".into(),
        };
        format!(", unless `proof total {name}{given}` shows that this never happens")
    }

    // The case that was found, without what it does not need, if that is all
    // of the gap.
    fn whole_case(&mut self, gap: &Gap<'_, 'a>, work: &mut usize) -> Option<Vec<Formula<'a>>> {
        let mut tests = gap.case.as_ref()?[gap.forms.len()..].to_vec();
        if tests.len() > TESTS {
            return None;
        }
        for at in (0..tests.len()).rev() {
            // The parts of a value are there because of its form.
            if matches!(&tests[at], Formula::Atomic(Atom::Equal(_, form))
                if self.book.signature.forms.of(form).is_some())
            {
                continue;
            }
            let test = tests.remove(at);
            let mut near = gap.near.iter();
            let closed = near.all(|line| {
                let known = gap.forms.iter().chain(&tests);
                self.exclude(known.chain(&line.guard), work)
            });
            if !closed {
                tests.insert(at, test);
            }
        }
        let none = gap
            .near
            .iter()
            .filter_map(|line| lines::denied(&line.guard));
        let none: Vec<_> = none.collect();
        let whole = tests.iter().all(|test| {
            let other = not(test);
            let known = gap.forms.iter().chain(&none);
            self.exclude(known.chain([&other]), work)
        });
        whole.then_some(tests)
    }

    // For each line that not all of its conditions hold. Those that hold here
    // anyway are left out.
    fn denials(&mut self, gap: &Gap<'_, 'a>, work: &mut usize) -> Option<Vec<Formula<'a>>> {
        let mut none: Vec<Formula<'a>> = vec![];
        for line in &gap.near {
            // Each of them takes some letters.
            if none.len() * 4 > SHORT {
                return None;
            }
            let mut tests = conditions(&line.guard);
            tests.retain(|test| {
                let other = not(test);
                let known = gap.forms.iter().chain(&none);
                !self.exclude(known.chain([&other]), work)
            });
            let tests = all(tests.into_iter().cloned().collect())?;
            let test = not(&tests);
            // `not n >= 1` says `not n >= 2` as well. Only one of them is named.
            let known = gap.forms.iter().chain(&none);
            if self.exclude(known.chain([&tests]), work) {
                continue;
            }
            none.retain(|old| {
                let other = not(old);
                let known = gap.forms.iter().chain([&test, &other]);
                !self.exclude(known, work)
            });
            none.push(test);
        }
        Some(none)
    }

    // A condition in the names of the pattern.
    fn test(&self, test: &Formula<'a>, names: &mut Names<'a>) -> String {
        let forms = &self.book.signature.forms;
        let test = match test {
            Formula::Atomic(Atom::Equal(value, form))
                if forms
                    .of(form)
                    .is_some_and(|own| *form == Forms::whole(own, value)) =>
            {
                Formula::Atomic(Atom::Is(value.clone(), form.clone()))
            }
            test => test.clone(),
        };
        let said = test.map(&mut |term| self.say(&term.long(&|_| false), names));
        said.to_string()
    }

    // An input, or a part of one, as it stands in the pattern.
    fn say(&self, term: &Term<'a>, names: &mut Names<'a>) -> Term<'a> {
        if let Some(form) = self.form(term) {
            let own = self.book.signature.forms.of(form).expect("a form");
            let parts = own.parts.iter();
            let parts = parts.map(|part| self.say(&term.part(&part.0), names));
            return Term::call(own.name.clone(), parts.collect());
        }
        if self.of_input(term)
            && self.there(term)
            && let Some(kind) = self.book.signature.kind(term)
        {
            return Term {
                name: Symbol::input(self.called(term, names), &kind),
                args: None,
                short: None,
            };
        }
        let args = term.args.as_ref();
        Term {
            name: term.name.clone(),
            args: args.map(|args| args.iter().map(|arg| self.say(arg, names)).collect()),
            short: None,
        }
    }

    // The name in the line of the function, or the one that a step gives to
    // this part, or a letter. No name stands for two values.
    fn called(&self, value: &Term<'a>, names: &mut Names<'a>) -> &'a str {
        if let Some((_, name)) = names.used.iter().find(|known| known.0 == *value) {
            return name;
        }
        let inputs = self.inputs.as_deref().unwrap_or_default();
        let own = self.body.params.iter().zip(inputs);
        let mut own = own.filter(|(input, _)| input.local() == *value);
        let name = own.next().map(|(_, name)| *name).or_else(|| {
            let given = names.given.iter().filter(|known| known.0 == *value);
            let given = given.map(|known| known.1).chain(LETTERS);
            let free = |name: &&str| {
                let taken = self.book.signature.taken(name) || inputs.contains(name);
                !taken && names.used.iter().all(|known| known.1 != *name)
            };
            given.filter(|_| value.args.is_some()).find(free)
        });
        names.lacking |= name.is_none();
        let name = name.unwrap_or("_");
        names.used.push((value.clone(), name));
        name
    }

    // The forms that were reached, as `insert(_, Cons(x, _))`.
    fn place(&self, names: &Names<'a>) -> String {
        let params = self.body.params.iter().map(Parameter::local);
        let args: Vec<_> = params.map(|input| self.shape(&input, names)).collect();
        match args.is_empty() {
            true => format!("`{}`", self.body.name),
            false => format!("`{}({})`", self.body.name, args.join(", ")),
        }
    }

    fn shape(&self, value: &Term<'a>, names: &Names<'a>) -> String {
        let Some(form) = self.form(value) else {
            let known = names.used.iter().find(|known| known.0 == *value);
            return known.map_or("_", |known| known.1).into();
        };
        let own = self.book.signature.forms.of(form).expect("a form");
        let parts = own.parts.iter();
        let parts = parts.map(|part| self.shape(&value.part(&part.0), names));
        let parts: Vec<_> = parts.collect();
        match form.args.as_deref() {
            Some([]) | None => own.name.to_string(),
            _ => format!("{}({})", own.name, parts.join(", ")),
        }
    }
}
