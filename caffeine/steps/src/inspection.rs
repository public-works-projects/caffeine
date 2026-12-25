//! Read-only projection at an unfinished proof's insertion point. Discovery
//! cannot extend the book. Any proposed text must go through check_source.
mod outline;
pub use crate::syntax::{Atom, Formula, Parameter, Spec, Term};
use crate::{check::Signature, program::Program, replay::Origin};
pub use outline::{Arm, Body, Item};
use serde_json::Value;
use std::collections::BTreeMap;

pub struct FactOrigin {
    pub span: crate::Span,
    pub assumption: bool,
}

pub struct Prefix<'a> {
    signature: Signature<'a>,
    pub target: Spec<'a>,
    pub allows: Vec<(&'a str, crate::Span)>,
    pub not_offered: Vec<&'a str>,
    pub rules: Vec<Spec<'a>>,
    pub facts: Vec<Formula<'a>>,
    pub fact_origins: Vec<FactOrigin>,
    pub postulates: std::collections::BTreeSet<&'a str>,
    /// The target's proof as written.
    pub body: Body<'a>,
    pub insert: usize,
    pub needs_close: bool,
}

/// Return the ordinary submitted report and, only at a missing or open
/// close, the verified prefix before it. Never skip an earlier failing line.
pub fn inspect(source: &str) -> (Value, Option<Prefix<'_>>) {
    let mut program = Program::default();
    let error = program.run(source).err();
    let offset = error.as_ref().map_or(source.len(), |e| e.span.start);
    let repair = program.repair(source, error.as_ref()).ok().flatten();
    let report = program.report(source, offset, error);
    (
        report,
        repair.and_then(|needs_close| extract(program, source, offset, needs_close)),
    )
}

impl Program<'_> {
    // A bad setting blocks only the finder. Both API entry points must agree
    // on whether a solver call is possible, independent of the editor cursor.
    pub(crate) fn repair(
        &self,
        source: &str,
        error: Option<&crate::Diagnostic>,
    ) -> crate::Result<Option<bool>> {
        let slot = self.insertion(source, error);
        if let (Some(_), Some(proof), Some(error)) = (slot, self.proofs.last(), error) {
            for (name, span) in proof.offers.at(error.span.start) {
                if !self.book.offered.contains(name) {
                    return crate::fail(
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

    /// The submitted document has one eligible insertion point regardless
    /// of cursor position. The bool tells the writer to supply close.
    fn insertion(&self, source: &str, error: Option<&crate::Diagnostic>) -> Option<bool> {
        let error = error?;
        let proof = self.proofs.last()?;
        // The current discovery adapter accepts only a flat proof or a single
        // initial opening of the outer implication. Never export sibling facts.
        let spec = &self.book.specs[proof.name];
        let outer = matches!(spec.statement, Formula::Implies(..));
        if proof.scopes.iter().any(|scope| scope.arm.is_some())
            || proof.scopes.len() > 2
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

fn extract<'a>(
    mut program: Program<'a>,
    source: &'a str,
    insert: usize,
    needs_close: bool,
) -> Option<Prefix<'a>> {
    let body = program.outline(source, program.proofs.last()?).ok()?;
    let proof = program.proofs.pop()?;
    let mut book = program.book;
    let target = book.specs.remove(proof.name)?;
    let mut rules: Vec<_> = book
        .specs
        .into_values()
        .filter(|s| book.offered.contains(s.name))
        .collect();
    rules.sort_by_key(|s| s.span.start);
    let allows: Vec<_> = proof.offers.at(insert).collect();
    let offered: std::collections::BTreeSet<_> = allows.iter().map(|&(name, _)| name).collect();
    // Both the query and the local writer consume this single list, in
    // declaration order. The solver's rule indices belong to this query.
    let (rules, omitted): (Vec<_>, Vec<_>) =
        rules.into_iter().partition(|s| offered.contains(s.name));
    let not_offered = omitted.into_iter().map(|s| s.name).collect();
    let assumption = proof
        .facts
        .first()
        .filter(|f| matches!(f.origin, Origin::Assume))
        .map(|f| f.span.clone());
    let (facts, fact_origins) = proof
        .facts
        .into_iter()
        .filter(|f| !f.conditional() && !matches!(f.formula, Formula::And(_)))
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
        allows,
        not_offered,
        rules,
        postulates: book.standing.assumed().collect(),
        facts,
        fact_origins,
        body,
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

impl Formula<'_> {
    /// Test the shape of a possible replacement. The writer must still
    /// establish both the equivalence and the earlier formula in scope.
    pub fn rewrites(&self, before: &Formula, after: &Formula) -> bool {
        matches!(self, Self::Iff(l, r) if crate::replace::equivalent(before, after, l, r))
    }
}

/// Use bare nullary calls in a verified Steps source excerpt for display.
/// Keep comments, including comments inside an empty argument list. Proof
/// coordinates and edits always refer to the original buffer.
pub fn bare_calls(source: &str) -> String {
    let Ok(tokens) = crate::lex::tokens(source, |_| {}) else {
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
            } else if result.ends_with(crate::lex::word)
                && source[pair[1].end..].starts_with(crate::lex::word)
            {
                result.push(' ');
            }
            start = pair[1].end;
        }
    }
    result.push_str(&source[start..]);
    result
}
