//! What there is to show about the steps of a function, in words that a file
//! can say: for its inputs, without the names that only a left side gives. And
//! a proof to copy, where `..` is for the author to fill in.
use super::glue::Part;
use super::lines::conditions;
use super::*;
use caffeine_language::read::all;

/// What a value without a name can be called.
pub(super) const LETTERS: [&str; 12] = ["a", "b", "c", "d", "e", "g", "h", "i", "j", "k", "m", "n"];

/// Its place among other conditions, whichever of the steps comes first in the
/// file. A form comes before the conditions, and before the forms of its parts.
pub(super) fn order<'a>(formula: &Formula<'a>) -> (bool, usize, Vec<Term<'a>>, String) {
    let (long, mut terms) = (formula.long(&|_| false), vec![]);
    let text = long.to_string();
    long.map(&mut |term| {
        terms.push(term.clone());
        term.clone()
    });
    match formula {
        Formula::Atomic(Atom::Is(..)) => (false, text.len(), terms, text),
        _ => (true, 0, terms, text),
    }
}

// The same conditions, without names that only a left side gives.
pub(super) fn plain<'t, 'a: 't>(
    forms: &Forms<'a>,
    guard: impl IntoIterator<Item = &'t Formula<'a>>,
) -> Vec<Formula<'a>> {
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
            let part = value.part(&part.0);
            if forms.of(arg).is_some() {
                heading(forms, &part, arg, out);
            } else if *arg != part {
                out.push(Formula::Atomic(Atom::Equal(part, arg.clone())));
            }
        }
    }
    let mut all = vec![];
    let guard: Vec<_> = guard.into_iter().cloned().collect();
    for test in conditions(&guard) {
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
    once.sort_by_cached_key(order);
    once
}

// What only asks for a form is never in doubt.
pub(super) fn doubtful(guard: &[Formula]) -> bool {
    let sure = |test: &Formula| matches!(test, Formula::Atomic(Atom::Is(..)));
    !guard.iter().all(sure)
}

/// The same term with the inputs of the function by name.
pub(super) fn put<'a>(term: &Term<'a>, body: &Body<'a>, inputs: &[Parameter<'a>]) -> Term<'a> {
    let args = term.args.as_ref();
    let input = body
        .params
        .iter()
        .position(|one| one.name == term.name.text());
    Term {
        name: match (args, input) {
            (None, Some(at)) => Symbol::input(inputs[at].name),
            _ => term.name.clone(),
        },
        args: args.map(|args| args.iter().map(|arg| put(arg, body, inputs)).collect()),
        short: None,
    }
}

impl<'a> Program<'a> {
    /// The inputs of a function, each with a name that is free.
    pub(super) fn inputs_named(&self, body: &Body<'a>) -> Option<Vec<Parameter<'a>>> {
        let mut inputs = self.inputs[body.name].0.clone();
        for at in 0..inputs.len() {
            if inputs[at].name == "_" || self.book.signature.taken(inputs[at].name) {
                let mut free = LETTERS.iter().filter(|letter| {
                    let taken = self.book.signature.taken(letter);
                    !taken && inputs.iter().all(|input| input.name != **letter)
                });
                inputs[at].name = free.next()?;
            }
        }
        Some(inputs)
    }

    /// A proof to copy. Nothing if there is no name left for an input.
    pub(super) fn frame(&self, body: &Body<'a>, parts: &[Part<'a>]) -> String {
        // More than these help nobody to see how it goes.
        const MOST: usize = 6;
        let Some(inputs) = self.inputs_named(body) else {
            return String::new();
        };
        let said = |formula: &Formula<'a>| formula.map(&mut |term| put(term, body, &inputs));
        let names: Vec<_> = inputs.iter().map(|input| input.name).collect();
        let given = match names.is_empty() {
            true => String::new(),
            false => format!("({})", names.join(", ")),
        };
        let mut lines = vec![format!("proof valid {}{given} {{", body.name)];
        for part in &parts[..parts.len().min(MOST)] {
            let claim = format!("{} by ..", said(&part.claim));
            let guard = all(part.guard.clone()).map(|guard| said(&guard));
            match guard {
                None => lines.push(format!("    {claim}")),
                Some(guard) if parts.len() == 1 => {
                    lines.push(format!("    assume {guard}"));
                    lines.push(format!("    {claim}"));
                }
                Some(guard) => {
                    lines.push(format!("    if {guard} {{"));
                    lines.push(format!("        {claim}"));
                    lines.push("    }".to_owned());
                }
            }
        }
        if parts.len() > MOST {
            lines.push(format!("    // and {} more", parts.len() - MOST));
        }
        lines.extend(["    done".to_owned(), "}".to_owned()]);
        lines.iter().map(|line| format!("\n    {line}")).collect()
    }
}
