//! Read-only projection at an unfinished proof's insertion point. Discovery
//! cannot extend the book. Any proposed text must go through check_source.
pub use crate::syntax::{Atom, Formula, Parameter, Spec, Term};
use crate::{check::Signature, program::Program};
use serde_json::Value;
use std::collections::BTreeMap;

pub struct Prefix<'a> {
    signature: Signature<'a>,
    pub target: Spec<'a>,
    pub rules: Vec<Spec<'a>>,
    pub facts: Vec<Formula<'a>>,
    pub insert: usize,
    pub needs_close: bool,
}

/// Return the ordinary submitted report and, only at a missing or open
/// close, the verified prefix before it. Never skip an earlier failing line.
pub fn inspect(source: &str) -> (Value, Option<Prefix<'_>>) {
    let mut program = Program::default();
    let error = program.run(source).err();
    let offset = error.as_ref().map_or(source.len(), |e| e.span.start);
    let token = error.as_ref().map(|e| &source[e.span.clone()]);
    let report = program.report(source, offset, error);
    let prefix = match token {
        Some("close" | "}") if report["status"] == "open" => {
            extract(program, offset, token == Some("}"))
        }
        _ => None,
    };
    (report, prefix)
}

fn extract(mut program: Program<'_>, insert: usize, needs_close: bool) -> Option<Prefix<'_>> {
    let proof = program.proofs.pop()?;
    if proof.close.is_some() || !proof.span.contains(&insert) {
        return None;
    }
    let mut book = program.book;
    let target = book.specs.remove(proof.name)?;
    let mut rules: Vec<_> = book
        .specs
        .into_values()
        .filter(|s| book.admitted.contains_key(s.name))
        .collect();
    rules.sort_by_key(|s| s.span.start);
    Some(Prefix {
        signature: book.signature,
        target,
        rules,
        facts: proof.facts.into_iter().map(|f| f.formula).collect(),
        insert,
        needs_close,
    })
}

impl<'a> Prefix<'a> {
    pub fn sorts(&self) -> impl Iterator<Item = &'a str> + '_ {
        self.signature.sorts.iter().copied()
    }

    pub fn symbols(&self) -> impl Iterator<Item = (&'a str, &[&'a str], Option<&'a str>)> + '_ {
        self.signature
            .symbols
            .iter()
            .map(|(&name, rank)| (name, rank.inputs.as_slice(), rank.output))
    }

    /// Recover the whole typed source instance. This confers no proof status.
    pub fn instance(
        &self,
        rule: &Spec<'a>,
        args: &[Term<'a>],
        fuel: &mut usize,
    ) -> Option<Formula<'a>> {
        if rule.params.len() != args.len() {
            return None;
        }
        let mut subst = BTreeMap::new();
        for (param, arg) in rule.params.iter().zip(args) {
            self.signature
                .check(arg, &self.target.params, Some(param.sort), &rule.span)
                .ok()?;
            subst.insert(param.name, arg);
        }
        rule.statement.instantiate(&subst, fuel, &rule.span).ok()
    }
}
