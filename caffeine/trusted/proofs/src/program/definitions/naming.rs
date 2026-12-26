//! How a gap is called: `max(_, _)` if `not Le(a, b) and not Le(b, a)`, or
//! where none of some steps applies. Every gap has one line.
use super::gaps::{Gap, Search};
use super::lines::conditions;
use super::*;
use caffeine_language::read::all;

// How long conditions may be that are written out. For longer ones the steps
// are named that have them.
const SHORT: usize = 60;
// How many conditions of a case are tried without.
const TESTS: usize = 12;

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
            let text = self.place() + &self.rest(&gap, work);
            match gap.case {
                Some(_) => sure.push(text),
                None => unsure.push(text),
            }
        }
        self.known.clear();
        (sure, unsure)
    }

    // Which of the inputs of these forms are left out.
    fn rest(&mut self, gap: &Gap<'_, 'a>, work: &mut usize) -> String {
        if gap.near.is_empty() {
            return String::new();
        }
        let tests = self.whole_case(gap, work);
        let tests = tests.or_else(|| self.denials(gap, work));
        if let Some(tests) = tests {
            let tests: Vec<_> = tests.iter().map(|test| self.test(test)).collect();
            let text = tests.join(" and ");
            if text.chars().count() <= SHORT {
                return format!(" if `{text}`");
            }
        }
        let mut steps: Vec<_> = gap.near.iter().map(|line| line.spec).collect();
        let mut seen = BTreeSet::new();
        steps.retain(|step| seen.insert(*step));
        match steps[..] {
            [step] => format!(" where `{step}` does not apply"),
            _ => format!(" where none of `{}` applies", steps.join("`, `")),
        }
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
            if !none.contains(&test) {
                none.push(test);
            }
        }
        Some(none)
    }

    fn test(&self, test: &Formula<'a>) -> String {
        match test {
            Formula::Atomic(Atom::Equal(value, form))
                if self
                    .book
                    .signature
                    .forms
                    .of(form)
                    .is_some_and(|own| *form == Forms::whole(own, value)) =>
            {
                Formula::Atomic(Atom::Is(value.clone(), form.clone())).to_string()
            }
            test => test.to_string(),
        }
    }

    // The forms that were reached, as `insert(_, Cons(_, _))`.
    fn place(&self) -> String {
        let params = self.body.params.iter().map(Parameter::local);
        let args: Vec<_> = params.map(|input| self.shape(&input)).collect();
        match args.is_empty() {
            true => format!("`{}`", self.body.name),
            false => format!("`{}({})`", self.body.name, args.join(", ")),
        }
    }

    fn shape(&self, value: &Term<'a>) -> String {
        let Some(form) = self.form(value) else {
            return "_".into();
        };
        let own = self.book.signature.forms.of(form).expect("a form");
        let parts = own.parts.iter();
        let parts: Vec<_> = parts.map(|part| self.shape(&value.part(part.0))).collect();
        match form.args.as_deref() {
            Some([]) | None => own.name.into(),
            _ => format!("{}({})", own.name, parts.join(", ")),
        }
    }
}
