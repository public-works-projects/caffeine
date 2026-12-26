//! `def spec`: a statement that is true because it says what a function is.
//! Each of its lines is about the function on its left side. All lines about
//! one function are judged together, whichever specs they stand in: they give
//! one answer for each input, every input has an answer or is left open on
//! purpose, and the function comes to an end.
mod agree;
mod gaps;
mod lines;
mod smaller;

use super::statements::ask;
use super::*;
use crate::measure::{Relation, circle, hint, unshown};
use crate::replay::{Definition, Meaning};
use caffeine_language::forms::Forms;
use caffeine_language::syntax::{Atom, Formula, Spec, Term};
use caffeine_propagator::{Core, PROOF, Sizes};
use std::collections::BTreeSet;

// What a line says that `f` is.
enum Answer<'a> {
    Value(Term<'a>),
    Holds(bool),
    Same(Formula<'a>),
}

/// One line of a `def spec`, in terms of the inputs of its function.
struct Entry<'a> {
    span: Span,
    // The spec it stands in.
    spec: &'a str,
    // The forms on its left side, and the conditions it stands under.
    guard: Vec<Formula<'a>>,
    answer: Answer<'a>,
}

pub(super) struct About<'a> {
    function: &'a str,
    entry: Entry<'a>,
    // The empty branches of its spec, seen from its left side.
    open: Vec<Vec<Formula<'a>>>,
}

/// All that is said about one function.
struct Body<'a> {
    name: &'a str,
    // Named by their places.
    params: Vec<Parameter<'a>>,
    measure: Option<Measure>,
    entries: Vec<Entry<'a>>,
    open: Vec<Vec<Formula<'a>>>,
}

// One place where a definition uses one from its own group, or itself.
struct Call<'a> {
    from: usize,
    entry: usize,
    to: usize,
    call: Term<'a>,
    // What its own line supposes there, besides the headings.
    known: Vec<Formula<'a>>,
}

// Names for the inputs of any function. No text can write them.
const PLACES: [u8; 256] = [b' '; 256];
const SPOKEN: [&str; 8] = [
    "input 1", "input 2", "input 3", "input 4", "input 5", "input 6", "input 7", "input 8",
];

// The input at this place. In a message it has the name that its function
// gives it.
fn place<'a>(at: usize, inputs: &[Parameter<'a>]) -> Term<'a> {
    const NAMES: &str = match std::str::from_utf8(&PLACES) {
        Ok(names) => names,
        Err(_) => "",
    };
    Term {
        name: &NAMES[..=at],
        args: None,
        short: Some(match inputs[at].name {
            "_" => SPOKEN.get(at).unwrap_or(&"a later input"),
            name => name,
        }),
    }
}

impl<'a> Program<'a> {
    pub(super) fn definition(
        &mut self,
        p: &mut Reader<'a>,
        start: usize,
        out: &mut Vec<About<'a>>,
    ) -> Result<()> {
        p.expect("def")?;
        let (spec, text) = p.spec(start)?;
        let (name, span) = (spec.name, spec.span.clone());
        // It may have the name of the one function that it is about.
        let shared = self.inputs.contains_key(name);
        match shared {
            true => self.same_name(&spec)?,
            false => self.book.signature.statement(&spec)?,
        }
        self.written(&spec, &text)?;
        let advice = "Name it in a heading of `match`, or say so in a condition, as in";
        self.guarded(&spec, advice, " implies ..")?;
        let before = out.len();
        self.lines(&spec, &text, out)?;
        let own = &out[before..];
        if own.is_empty() {
            return fail("invalid", span, format!("`{name}` says nothing"));
        }
        if shared && let Some(other) = own.iter().find(|line| line.function != name) {
            return fail(
                "invalid",
                span,
                format!(
                    "The spec `{name}` also says what `{}` is. Choose a name that is not that of \
                     a function",
                    other.function
                ),
            );
        }
        self.book.by_definition.insert(name);
        let says = spec.statement.long(&|_| false);
        if shared {
            let params = spec.params;
            let definition = Definition { params, says, span };
            self.book.definitions.insert(name, definition);
            return Ok(());
        }
        p.heads.insert(name, spec.params.len());
        self.declarations.push(("spec", name));
        let statement = says;
        self.book.specs.insert(name, Spec { statement, ..spec });
        self.book.standing.prove(name, BTreeSet::new());
        Ok(())
    }

    // `by f(..)` gives values to the spec as to the function.
    fn same_name(&mut self, spec: &Spec<'a>) -> Result<()> {
        let (name, span) = (spec.name, spec.span.clone());
        if self.book.by_definition.contains(name) {
            return fail("invalid", span, format!("Two specs have the name `{name}`"));
        }
        let given = spec.params.iter().map(|param| param.sort);
        if !given.eq(self.inputs[name].0.iter().map(|input| input.sort)) {
            let message = format!(
                "`{name}` has other inputs than this spec. Give both the same, or choose another \
                 name for the spec"
            );
            return fail("invalid", span, message);
        }
        self.book.signature.inputs(spec)
    }

    /// Ask of all `def spec` together whether they can be meant.
    pub(super) fn definitions(&mut self, p: &Reader<'a>, lines: Vec<About<'a>>) -> Result<()> {
        let mut bodies: Vec<Body<'a>> = vec![];
        for line in lines {
            let at = bodies.iter().position(|body| body.name == line.function);
            let at = at.unwrap_or_else(|| {
                let (inputs, measure) = &self.inputs[line.function];
                let params = inputs.iter().enumerate().map(|(at, input)| Parameter {
                    name: place(at, inputs).name,
                    ..input.clone()
                });
                bodies.push(Body {
                    name: line.function,
                    params: params.collect(),
                    measure: measure.clone(),
                    entries: vec![],
                    open: vec![],
                });
                bodies.len() - 1
            });
            bodies[at].entries.push(line.entry);
            bodies[at].open.extend(line.open);
        }
        let mut work = self.left.unwrap_or(PROOF);
        for body in &bodies {
            self.book.agree(p, body, &mut work)?;
        }
        self.shrink(p, &bodies, &mut work)?;
        for body in &bodies {
            // What is left out may stand where the file could not be read.
            let whole = self.unread.is_none();
            let meaning = self.book.meaning(body, whole, &mut work)?;
            self.book.meanings.insert(body.name, meaning);
        }
        self.left = Some(work);
        Ok(())
    }
}
