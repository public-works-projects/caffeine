mod audit;
mod blocks;
mod data;
mod definitions;
mod links;
pub mod patterns;
use crate::measure::Measure;
use crate::replay::{Book, Proof};
use caffeine_language::read::Reader;
use caffeine_language::{Result, Span, fail};
pub use links::{Links, Uses};
use std::collections::BTreeMap;

#[derive(Default)]
pub struct Program<'a> {
    pub book: Book<'a>,
    pub proofs: Vec<Proof<'a>>,
    pub postulates: BTreeMap<&'a str, &'static str>,
    // Kind and name of each declaration, in the order of the source.
    pub declarations: Vec<(&'static str, &'a str)>,
    /// Only in a file that is read twice.
    links: Option<Links<'a>>,
    // The work that is left for the rest of the file.
    left: Option<usize>,
    // A citation that was good until a proof further down.
    later: Option<(Span, String)>,
}

impl<'a> Program<'a> {
    pub fn run(&mut self, source: &'a str) -> Result<()> {
        let result = self.read(source);
        self.audit()?;
        result
    }

    // Work outside the lines of proofs. It counts like theirs.
    fn charge(&mut self, units: usize, span: Span) -> Result<()> {
        let left = self.left.unwrap_or(caffeine_propagator::FILE);
        let Some(left) = left.checked_sub(units) else {
            return fail("unsupported", span, crate::replay::TOO_MUCH);
        };
        self.left = Some(left);
        Ok(())
    }

    fn read(&mut self, source: &'a str) -> Result<()> {
        let mut p = Reader::new(source)?;
        let (below, several) = p.cites_below();
        self.book.twice = below || p.declares_data();
        if self.book.twice || several {
            let proofs = self.declarations(&mut p)?;
            self.link(&mut p, &proofs)?;
            for place in proofs {
                let (end, start) = (p.place(), p.go(place));
                self.proof(&mut p, start)?;
                p.go(end);
            }
        }
        while !p.current().is_empty() {
            let start = p.here().start;
            match p.current() {
                "sort" | "predicate" | "function" => self.signature(&mut p, start)?,
                "spec" | "postulate" => self.statement(&mut p, start)?,
                "proof" => self.proof(&mut p, start)?,
                _ => {
                    return fail("unsupported", p.here(), "Expected a declaration or proof");
                }
            }
        }
        self.charge(self.book.standing.work_of_all(), p.here())?;
        if let Some((span, message)) = self.later.take() {
            return fail("invalid", span, message);
        }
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
                format!("Missing proof or postulate for `{}`", spec.name),
            );
        }
        if self.proofs.is_empty() && self.book.definitions.is_empty() {
            return fail("open", p.here(), "No proof submitted");
        }
        Ok(())
    }

    fn signature(&mut self, p: &mut Reader<'a>, start: usize) -> Result<()> {
        let kind = p.current();
        p.expect(kind)?;
        let name = p.name()?;
        if kind == "sort" {
            self.declarations.push(("sort", name));
            return self.book.signature.sort(name, p.through(start));
        }
        let inputs = if p.current() == "(" {
            p.list(Reader::name)?
        } else {
            vec![]
        };
        let output = if kind == "function" {
            p.expect("->")?;
            Some(p.name()?)
        } else {
            None
        };
        let rank = inputs.len();
        let kind = output.map_or("pred", |_| "fun");
        self.declarations.push((kind, name));
        self.book
            .signature
            .symbol(name, inputs, output, p.through(start))?;
        p.heads.insert(name, rank);
        Ok(())
    }

    pub fn stands(&self, name: &str) -> bool {
        self.book.standing.postulated(name) || self.book.standing.proved(name)
    }

    fn declared(&self, name: &str, span: &Span, p: &mut Reader) -> Result<()> {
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
        if self.stands(name) {
            return fail(
                "invalid",
                span,
                format!("Spec `{name}` already has a justification"),
            );
        }
        Ok(())
    }

    fn statement(&mut self, p: &mut Reader<'a>, start: usize) -> Result<()> {
        let postulate = p.eat("postulate");
        if postulate && p.newline() {
            return fail(
                "invalid",
                p.here(),
                "Write `postulate spec` or `postulate name` on one line",
            );
        }
        let inline = p.current() == "spec";
        let name = if inline {
            let spec = p.spec(start)?;
            self.book.signature.statement(&spec)?;
            let name = spec.name;
            p.heads.insert(name, spec.params.len());
            self.book.specs.insert(name, spec);
            self.declarations.push(("spec", name));
            self.guarded(name)?;
            name
        } else {
            let name = p.name()?;
            self.pending(name, p.through(start), p)?;
            name
        };
        if postulate {
            self.declarations.push(("post", name));
            self.postulates
                .insert(name, if inline { "inline" } else { "separate" });
            self.book.standing.postulate(name);
        }
        Ok(())
    }

    fn proof(&mut self, p: &mut Reader<'a>, start: usize) -> Result<()> {
        // Symbols copied into the rules that this proof names.
        let mut fuel = 65536;
        p.expect("proof")?;
        let name = p.name()?;
        self.declared(name, &p.through(start), p)?;
        p.expect("{")?;
        let work = self.book.standing.work();
        let links = self.links.as_ref();
        let work = links.map_or(work, |links| work + links.work());
        self.charge(work, p.through(start))?;
        let standing = self.book.standing.without(Some(name));
        self.book.offered = standing;
        let mut proof = Proof::new(
            name,
            start..p.proof_end(),
            &self.book.specs[name].statement,
            &self.book.signature.forms,
        );
        proof.work = self.left.expect("it was charged");
        let cited = p.cited().into_iter();
        let cited: Vec<_> = cited
            .filter(|one| self.book.specs.contains_key(one.0))
            .collect();
        proof.named = cited.iter().map(|one| one.0).collect();
        if self.links.is_some() {
            let own = self.measure(p, name)?;
            let mut uses = self.uses(p, name, proof.named.clone(), own.as_ref())?;
            // Of two proofs that lean on each other the later one is to blame.
            for (used, span) in cited {
                if used != name
                    && self.book.offered.contains(used)
                    && let Some(message) = uses.cited.insert(used, None).flatten()
                {
                    self.later.get_or_insert((span, message));
                }
            }
            proof.uses = Some(uses);
        }
        self.proofs.push(proof);
        let proof = self.proofs.last_mut().unwrap();
        while proof.close.is_none() {
            if matches!(p.current(), "}" | "") {
                return fail("open", p.here(), "Missing final `close`");
            }
            blocks::statement(p, &self.book, proof, &mut fuel, 0)?;
            self.left = Some(proof.work);
        }
        p.expect("}")?;
        // A later rule may use only a fully checked, closed statement.
        proof.checked = true;
        let cited = proof.dependencies.clone();
        self.book.standing.prove(name, cited);
        Ok(())
    }
}
