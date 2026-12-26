mod audit;
mod blocks;
mod data;
mod definitions;
mod each;
mod follows;
mod links;
pub mod patterns;
mod statements;
mod waits;
use crate::measure::Measure;
use crate::replay::{Book, Proof};
use crate::standing::Names;
use caffeine_language::read::Reader;
use caffeine_language::syntax::{Parameter, Spec};
use caffeine_language::{Diagnostic, Result, Span, fail};
use definitions::Stated;
pub use each::{Broken, Seen};
pub use links::{Links, Uses};
use std::collections::{BTreeMap, BTreeSet};
pub use waits::Waits;

#[derive(Default)]
pub struct Program<'a> {
    pub book: Book<'a>,
    pub proofs: Vec<Proof<'a>>,
    pub postulates: BTreeMap<&'a str, &'static str>,
    // Kind and name of each declaration, in the order of the source.
    pub declarations: Vec<(&'static str, &'a str)>,
    // The inputs of each function and predicate, and what gets smaller.
    inputs: BTreeMap<&'a str, (Vec<Parameter<'a>>, Option<Measure<'a>>)>,
    // The proofs that the steps of a function agree, and those that they leave
    // nothing out (`true`).
    glue: BTreeMap<(&'a str, bool), Stated<'a>>,
    // The statements that have a proof somewhere in the file.
    written: Names<'a>,
    // For each proof that a function leaves nothing out, who uses that one.
    users: BTreeMap<&'a str, Names<'a>>,
    /// Only in a file that is read twice.
    links: Option<Links<'a>>,
    // Where that reading stopped, if not at the end, and the names that may
    // be declared from there on.
    unread: Option<(usize, BTreeSet<&'a str>)>,
    // The work that is left outside the lines of proofs. Each proof has
    // its own.
    left: Option<usize>,
    // Citations that were good until a proof further down, each with the
    // number of its proof.
    later: Vec<(usize, Span, String)>,
    /// Proofs that failed before their first line.
    pub broken: Vec<Broken<'a>>,
    first: Option<Diagnostic>,
    /// Why the rest of the file was not read.
    pub stopped: Option<Diagnostic>,
}

impl<'a> Program<'a> {
    // Definitions, and who rests on whom.
    fn charge(&mut self, units: usize, span: Span) -> Result<()> {
        let left = self.left.unwrap_or(caffeine_propagator::PROOF);
        let Some(left) = left.checked_sub(units) else {
            return self.exhausted(span);
        };
        self.left = Some(left);
        Ok(())
    }

    fn exhausted<T>(&self, span: Span) -> Result<T> {
        let message = "This file is too much work to check. Divide it into smaller files.";
        fail("unsupported", span, message)
    }

    // Judges all there is, and gives the end of the file.
    fn read(&mut self, source: &'a str, seen: Seen<'_, 'a>) -> Result<Span> {
        let mut p = Reader::new(source)?;
        if p.whole {
            self.book.signature.whole_numbers(p.has_numbers());
        }
        self.written = p.with_proof().collect();
        let (below, several) = p.cites_below();
        self.book.twice = below || p.declares_data() || p.counts();
        if self.book.twice || several {
            let proofs = match (self.declarations(&mut p), &self.unread) {
                // Then the text that could not be read is the mistake.
                (Err(error), Some((place, _))) if self.lacks(&p, &error).is_some() => {
                    p.go(*place);
                    vec![]
                }
                (proofs, _) => proofs?,
            };
            self.link(&mut p, &proofs, seen)?;
            for place in proofs {
                let end = p.place();
                p.go(place);
                self.each(&mut p, seen)?;
                p.go(end);
            }
        }
        while !p.current().is_empty() {
            let start = p.here().start;
            match p.current() {
                "sort" | "predicate" | "function" => self.signature(&mut p, start)?,
                "spec" | "postulate" => self.statement(&mut p, start)?,
                "proof" => self.each(&mut p, seen)?,
                _ => return p.no_item(),
            }
        }
        self.charge(self.book.standing.work_of_all(), p.here())?;
        Ok(p.here())
    }

    // Every statement needs a reason, and the file something to check.
    fn complete(&self, end: Span) -> Result<()> {
        let pending = self
            .book
            .specs
            .values()
            .filter(|s| !self.stands(s.name))
            .min_by_key(|s| s.span.start);
        if let Some(spec) = pending {
            return fail(
                "open",
                spec.span.clone(),
                format!(
                    "Nothing stands behind `{0}`. Give it a proof, or write `postulate spec {0}` \
                     if you assume it, or `def spec {0}` if it only says what a function is",
                    spec.name
                ),
            );
        }
        if self.proofs.is_empty() && self.book.meanings.is_empty() {
            return fail("open", end, "No proof submitted");
        }
        Ok(())
    }

    /// The statements that nobody has begun to prove. A proof may cite them,
    /// and waits for them.
    pub fn not_started(&self) -> impl Iterator<Item = &Spec<'a>> {
        let specs = self.book.specs.values();
        specs.filter(|spec| !self.stands(spec.name) && !self.written.contains(spec.name))
    }

    pub fn stands(&self, name: &str) -> bool {
        self.book.standing.postulated(name) || self.book.standing.proved(name)
    }

    fn declared(&self, name: &str, span: &Span, p: &mut Reader) -> Result<()> {
        if self.book.by_definition.contains_key(name) {
            return fail(
                "invalid",
                span.clone(),
                format!("`{name}` is true by definition. There is nothing to prove"),
            );
        }
        if !self.book.specs.contains_key(name) {
            return fail(
                "invalid",
                span.clone(),
                format!("No earlier spec named `{name}`"),
            );
        }
        if p.eat("(") {
            p.expect(")")?;
            if !self.book.specs[name].params.is_empty() {
                return fail(
                    "invalid",
                    span.clone(),
                    "Use the spec name alone for a parameterized spec",
                );
            }
        }
        Ok(())
    }

    // A spec takes one postulate, and none once it is proved.
    fn pending(&self, name: &str, span: Span, p: &mut Reader) -> Result<()> {
        self.declared(name, &span, p)?;
        if self.stands(name) || self.book.unfinished.contains(name) {
            return fail(
                "invalid",
                span,
                format!("Spec `{name}` already has a justification"),
            );
        }
        Ok(())
    }

    fn proof(&mut self, p: &mut Reader<'a>, start: usize) -> Result<()> {
        // Symbols copied into the rules that this proof names.
        let mut fuel = 65536;
        p.expect("proof")?;
        let (name, of) = self.proof_of(p)?;
        if !of {
            self.declared(name, &p.through(start), p)?;
        }
        p.expect("{")?;
        let work = self.book.standing.work() + self.book.specs.len();
        let links = self.links.as_ref();
        let work = links.map_or(work, |links| work + links.work());
        self.charge(work, p.through(start))?;
        self.book.offered = self.usable(name);
        let mut proof = Proof::new(
            name,
            start..p.proof_end(),
            &self.book.specs[name].statement,
            &self.book.signature.forms,
        );
        let cited = p.cited().into_iter();
        let cited = cited.flat_map(|(used, span)| {
            let used = self.book.cites(used).into_iter();
            used.map(move |used| (used, span.clone()))
        });
        let cited: Vec<_> = cited.collect();
        for (used, span) in &cited {
            proof.named.entry(used).or_insert_with(|| span.clone());
        }
        if self.links.is_some() {
            let own = self.measure(p, name)?;
            let named = proof.named.keys().copied().collect();
            let mut uses = self.uses(p, name, named, own.as_ref())?;
            // Of two proofs that lean on each other the later one is to blame.
            for (used, span) in cited {
                if used != name
                    && self.book.offered.contains(used)
                    && let Some(message) = uses.cited.insert(used, None).flatten()
                {
                    self.later.push((self.proofs.len(), span, message));
                }
            }
            proof.uses = Some(uses);
        }
        self.proofs.push(proof);
        let proof = self.proofs.last_mut().unwrap();
        while proof.close.is_none() {
            if matches!(p.current(), "}" | "") {
                return fail("open", p.here(), "Missing final `done`");
            }
            blocks::statement(p, &self.book, proof, &mut fuel, 0)?;
        }
        p.expect("}")?;
        // A later rule may use only a fully checked, closed statement.
        proof.checked = true;
        let cited = proof.dependencies.clone();
        self.book.standing.prove(name, cited);
        Ok(())
    }
}
