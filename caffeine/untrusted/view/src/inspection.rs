//! Read-only projection at an unfinished proof's insertion point. Discovery
//! cannot extend the book. Any proposed text must go through check_source.
mod outline;
use crate::View;
pub use caffeine_closure::explain::{Joined, Pair, Why, Written};
use caffeine_language::check::Signature;
pub use caffeine_language::syntax::{Atom, Formula, Parameter, Spec, Term};
pub use caffeine_language::types::{Name, Symbol, Type, Word};
use caffeine_proofs::program::Program;
pub use outline::{Arm, Body, Item};
use serde_json::Value;
use std::collections::BTreeMap;

/// A form, and its parts with their types. The finder knows no type with
/// parameters, so here a name says it all.
pub type Shape<'a> = (&'a str, Vec<(&'a str, &'a str)>);
/// A function or predicate, the types of its inputs, and of what it gives.
pub type Ranked<'a> = (&'a str, Vec<&'a str>, Option<&'a str>);

pub struct Prefix<'a> {
    signature: Signature<'a>,
    pub target: Spec<'a>,
    pub allows: Vec<(&'a str, caffeine_language::Span)>,
    pub not_offered: Vec<&'a str>,
    pub rules: Vec<Spec<'a>>,
    pub postulates: std::collections::BTreeSet<&'a str>,
    /// The target's proof as written.
    pub body: Body<'a>,
    pub needs_close: bool,
}

/// Return the ordinary submitted report and, only at a missing or open
/// `done`, the target and its proof as written. A file that the finder does
/// not know yet has the reason as `beyond` in its report, and no target.
pub fn inspect(source: &str) -> (Value, Option<Prefix<'_>>) {
    let mut program = Program::default();
    // The finder works at the first mistake, with what stands above it.
    let mut there = None;
    let result = program.walk(source, &mut |program, error| {
        let view = View(program);
        let repair = view.repair(source, error);
        let needs_close = repair.as_ref().ok().copied().flatten();
        let prefix = needs_close.and_then(|close| extract(program, source, error, close));
        there = Some((repair, prefix, view.beyond()));
    });
    let error = result.err();
    let view = View(&program);
    let (repair, prefix, beyond) = there.unwrap_or_else(|| (Ok(None), None, view.beyond()));
    let offset = error.as_ref().map_or(source.len(), |e| e.span.start);
    let mut report = view.report(source, offset, error, repair);
    if let Some(why) = beyond {
        report["beyond"] = why.into();
    }
    (report, prefix)
}

impl View<'_, '_> {
    /// Why the finder leaves this file alone. It knows data types, so this
    /// is less than what the book calls beyond.
    fn beyond(&self) -> Option<&'static str> {
        if !self.book.meanings.is_empty() {
            return Some("has definitions");
        }
        if self.book.signature.numbers {
            return Some(self.book.beyond());
        }
        let uses = self.proofs.last().and_then(|proof| proof.uses.as_ref());
        if uses.is_some_and(|uses| !uses.group.is_empty()) {
            return Some("has a proof that uses its own statement");
        }
        let below = self.book.defines() && self.book.signature.forms.is_empty();
        below.then(|| self.book.beyond())
    }

    // A bad setting blocks only the finder. Both API entry points must agree
    // on whether a solver call is possible, independent of the editor cursor.
    pub fn repair(
        &self,
        source: &str,
        error: &caffeine_language::Diagnostic,
    ) -> caffeine_language::Result<Option<bool>> {
        let slot = self.insertion(source, error);
        if let (Some(_), Some(proof)) = (slot, self.proofs.last()) {
            for (name, span) in proof.offers.at(error.span.start) {
                if !self.book.offered.contains(name) {
                    return caffeine_language::fail(
                        "invalid",
                        span,
                        format!(
                            "Cannot offer `{name}`. Choose an earlier postulate or proved spec."
                        ),
                    );
                }
            }
        }
        Ok(slot)
    }

    /// A proof can be continued when every written line checks and only the
    /// goals are left, or when
    /// the first refused line stands below a block, whose arms may still lack
    /// what the line rests on. The bool tells the writer to supply `done`.
    fn insertion(&self, source: &str, error: &caffeine_language::Diagnostic) -> Option<bool> {
        let proof = self.proofs.last()?;
        if error.status != "open"
            || self.beyond().is_some()
            || proof.close.is_some()
            || !proof.span.contains(&error.span.start)
        {
            return None;
        }
        // A missing brace or an unreadable later line has no outline.
        let body = self.outline(source, proof).ok()?;
        (body.rests_on_arms(error.span.start) || error.span.start == body.end)
            .then(|| !source[body.end..].starts_with("done"))
    }
}

fn extract<'a>(
    program: &Program<'a>,
    source: &'a str,
    error: &caffeine_language::Diagnostic,
    needs_close: bool,
) -> Option<Prefix<'a>> {
    let (proof, book) = (program.proofs.last()?, &program.book);
    let body = View(program).outline(source, proof).ok()?;
    let target = book.specs.get(proof.name)?.clone();
    let others = book.specs.values().filter(|s| s.name != target.name);
    let mut rules: Vec<_> = others
        .filter(|s| book.offered.contains(s.name))
        .cloned()
        .collect();
    rules.sort_by_key(|s| s.span.start);
    let allows: Vec<_> = proof.offers.at(error.span.start).collect();
    let offered: std::collections::BTreeSet<_> = allows.iter().map(|&(name, _)| name).collect();
    // Both the query and the local writer consume this single list, in
    // declaration order. The solver's rule indices belong to this query.
    let (rules, omitted): (Vec<_>, Vec<_>) =
        rules.into_iter().partition(|s| offered.contains(s.name));
    let not_offered = omitted.into_iter().map(|s| s.name).collect();
    Some(Prefix {
        signature: book.signature.clone(),
        target,
        allows,
        not_offered,
        rules,
        postulates: book.standing.assumed().collect(),
        body,
        needs_close,
    })
}

impl<'a> Prefix<'a> {
    pub fn sorts(&self) -> impl Iterator<Item = &'a str> + '_ {
        // `Int` last, since every file has it and few use it.
        let (whole, own): (Vec<_>, Vec<_>) = (self.signature.sorts.iter().copied())
            .partition(|&sort| sort == caffeine_language::WHOLE);
        own.into_iter().chain(whole)
    }

    pub fn symbols(&self) -> impl Iterator<Item = Ranked<'a>> + '_ {
        self.signature.symbols.iter().map(|(&name, rank)| {
            let inputs = rank.inputs.iter().map(|sort| sort.name).collect();
            (name, inputs, rank.output.as_ref().map(|sort| sort.name))
        })
    }

    /// The data types, each with its forms and their parts.
    pub fn data(&self) -> impl Iterator<Item = (&'a str, Vec<Shape<'a>>)> + '_ {
        let forms = &self.signature.forms;
        let kinds = self.sorts().filter(|sort| forms.is_type(sort));
        kinds.map(|kind| {
            let own = Type::plain(kind);
            let shapes = forms.of_kind(&own).map(|form| {
                let parts = form
                    .parts
                    .iter()
                    .map(|(part, sort)| (part.text(), sort.name));
                (form.name.text(), parts.collect())
            });
            (kind, shapes.collect())
        })
    }

    /// The names that a heading may not give to a part.
    pub fn names(&self) -> impl Iterator<Item = &'a str> + '_ {
        let inputs = self.target.params.iter().map(|input| input.name);
        self.signature.names().chain(inputs)
    }

    /// An empty list of terms that knows the data types.
    pub fn written(&self) -> Written<'a> {
        Written::new(self.signature.forms.clone())
    }

    /// Recover the whole typed source instance. This confers no proof status.
    pub fn instance(
        &self,
        rule: &Spec<'a>,
        args: &[Term<'a, Word<'a>>],
        fuel: &mut usize,
    ) -> Option<Formula<'a>> {
        if rule.params.len() != args.len() {
            return None;
        }
        let args = rule.params.iter().zip(args).map(|(param, arg)| {
            self.signature
                .check(arg, &self.target.params, Some(&param.sort), &rule.span)
        });
        let args = args.collect::<Result<Vec<_>, _>>().ok()?;
        let names = rule.params.iter().map(|param| param.name);
        let subst: BTreeMap<_, _> = names.zip(&args).collect();
        rule.statement.instantiate(&subst, fuel, &rule.span).ok()
    }
}

/// Use bare nullary calls in a verified Caffeine source excerpt for display.
/// Keep comments, including comments inside an empty argument list. Proof
/// coordinates and edits always refer to the original buffer.
pub fn bare_calls(source: &str) -> String {
    let Ok(tokens) = caffeine_language::lex::tokens(source, |_| {}) else {
        return source.to_owned();
    };
    let mut result = String::new();
    let mut start = 0;
    for pair in tokens.windows(2) {
        if &source[pair[0].clone()] == "(" && &source[pair[1].clone()] == ")" {
            result.push_str(&source[start..pair[0].start]);
            let inner = &source[pair[0].end..pair[1].start];
            if !inner.trim().is_empty() {
                result.push_str(inner);
            } else if result.ends_with(caffeine_language::lex::word)
                && source[pair[1].end..].starts_with(caffeine_language::lex::word)
            {
                result.push(' ');
            }
            start = pair[1].end;
        }
    }
    result.push_str(&source[start..]);
    result
}
