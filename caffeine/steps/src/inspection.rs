//! Read-only projection at an unfinished proof's insertion point. Discovery
//! cannot extend the book. Any proposed text must go through check_source.
pub use crate::syntax::{Atom, Formula, Parameter, Spec, Term};
use crate::{check::Signature, program::Program, replay::Origin};
use serde_json::Value;
use std::collections::BTreeMap;

pub struct FactOrigin {
    pub span: crate::Span,
    pub assumption: bool,
}

pub struct Prefix<'a> {
    signature: Signature<'a>,
    pub target: Spec<'a>,
    pub rules: Vec<Spec<'a>>,
    pub facts: Vec<Formula<'a>>,
    pub fact_origins: Vec<FactOrigin>,
    pub postulates: std::collections::BTreeSet<&'a str>,
    pub insert: usize,
    pub needs_close: bool,
}

/// Return the ordinary submitted report and, only at a missing or open
/// close, the verified prefix before it. Never skip an earlier failing line.
pub fn inspect(source: &str) -> (Value, Option<Prefix<'_>>) {
    let mut program = Program::default();
    let error = program.run(source).err();
    let offset = error.as_ref().map_or(source.len(), |e| e.span.start);
    let repair = program.repair(source, error.as_ref());
    let report = program.report(source, offset, error);
    (
        report,
        repair.and_then(|needs_close| extract(program, offset, needs_close)),
    )
}

impl Program<'_> {
    /// The submitted document has one eligible insertion point regardless
    /// of cursor position. The bool tells the writer to supply close.
    pub(crate) fn repair(&self, source: &str, error: Option<&crate::Diagnostic>) -> Option<bool> {
        let error = error?;
        let proof = self.proofs.last()?;
        // The current discovery adapter accepts only a flat proof or a single
        // initial opening of the outer implication. Never export sibling facts.
        let spec = &self.book.specs[proof.name];
        let outer = matches!(spec.statement, Formula::Implies(..));
        if proof.scopes.len() > 2
            || (proof.scopes.len() == 2 && !outer)
            || (outer
                && proof
                    .facts
                    .first()
                    .is_some_and(|f| !matches!(f.origin, Origin::Assume)))
        {
            return None;
        }
        if error.status != "open"
            || proof.close.is_some()
            || !proof.span.contains(&error.span.start)
        {
            return None;
        }
        match source.get(error.span.clone())? {
            "close" => {
                // An open close stops replay before the reader checks the brace.
                // Inserting facts cannot repair a missing brace or a later line.
                let tail = source.get(error.span.end..proof.span.end)?;
                (crate::read::Reader::new(tail).ok()?.current() == "}").then_some(false)
            }
            "}" => Some(true),
            _ => None,
        }
    }
}

fn extract(mut program: Program<'_>, insert: usize, needs_close: bool) -> Option<Prefix<'_>> {
    let proof = program.proofs.pop()?;
    let mut book = program.book;
    let target = book.specs.remove(proof.name)?;
    let mut rules: Vec<_> = book
        .specs
        .into_values()
        .filter(|s| book.admitted.contains_key(s.name))
        .collect();
    rules.sort_by_key(|s| s.span.start);
    let assumption = proof
        .facts
        .first()
        .filter(|f| matches!(f.origin, Origin::Assume))
        .map(|f| f.span.clone());
    let (facts, fact_origins) = proof
        .facts
        .into_iter()
        .filter(|f| !matches!(f.formula, Formula::And(_)))
        .filter(|f| !matches!(f.origin, Origin::IffDirection { .. }))
        .map(|fact| {
            let origin = FactOrigin {
                span: fact.span.clone(),
                assumption: assumption.as_ref() == Some(&fact.span),
            };
            (fact.formula, origin)
        })
        .unzip();
    Some(Prefix {
        signature: book.signature,
        target,
        rules,
        postulates: program.postulates.into_keys().collect(),
        facts,
        fact_origins,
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
