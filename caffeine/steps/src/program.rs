use crate::read::Reader;
use crate::replay::{Book, Proof};
use crate::{Result, Span, fail};
use std::collections::BTreeMap;

#[derive(Default)]
pub(crate) struct Program<'a> {
    pub book: Book<'a>,
    pub proofs: Vec<Proof<'a>>,
    pub postulates: BTreeMap<&'a str, &'static str>,
}

impl<'a> Program<'a> {
    pub fn run(&mut self, source: &'a str) -> Result<()> {
        let mut p = Reader::new(source)?;
        let mut fuel = 65536;
        while !p.current().is_empty() {
            let start = p.here().start;
            match p.current() {
                "sort" | "predicate" | "function" => self.signature(&mut p, start)?,
                "spec" | "postulate" => self.statement(&mut p, start)?,
                "proof" => self.proof(&mut p, start, &mut fuel)?,
                _ => {
                    return fail(
                        "unsupported",
                        p.here(),
                        "Expected a Steps declaration or proof",
                    );
                }
            }
        }
        let pending = self
            .book
            .specs
            .values()
            .filter(|s| !self.book.admitted.contains_key(s.name))
            .min_by_key(|s| s.span.start);
        if let Some(spec) = pending {
            return fail(
                "open",
                spec.span.clone(),
                format!("Missing proof or postulate for `{}`", spec.name),
            );
        }
        if self.proofs.is_empty() {
            return fail("open", p.here(), "No proof submitted");
        }
        Ok(())
    }

    fn signature(&mut self, p: &mut Reader<'a>, start: usize) -> Result<()> {
        let kind = p.current();
        p.expect(kind)?;
        let name = p.name()?;
        if kind == "sort" {
            return self.book.signature.sort(name, p.through(start));
        }
        let inputs = p.list(Reader::name)?;
        let output = if kind == "function" {
            p.expect("->")?;
            Some(p.name()?)
        } else {
            None
        };
        self.book
            .signature
            .symbol(name, inputs, output, p.through(start))
    }

    fn pending(&self, name: &str, span: Span) -> Result<()> {
        if !self.book.specs.contains_key(name) {
            return fail("invalid", span, format!("No earlier spec named `{name}`"));
        }
        if self.book.admitted.contains_key(name) {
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
            self.book.specs.insert(name, spec);
            name
        } else {
            let name = p.name()?;
            self.pending(name, p.through(start))?;
            name
        };
        if postulate {
            self.postulates
                .insert(name, if inline { "inline" } else { "separate" });
            self.book.admitted.insert(name, [name].into());
        }
        Ok(())
    }

    fn proof(&mut self, p: &mut Reader<'a>, start: usize, fuel: &mut usize) -> Result<()> {
        p.expect("proof")?;
        let name = p.name()?;
        self.pending(name, p.through(start))?;
        p.expect("{")?;
        let mut proof = Proof::new(name, start..p.proof_end(), &self.book.specs[name].statement);
        if let Some(previous) = self.proofs.last() {
            proof.work = previous.work;
        }
        self.proofs.push(proof);
        let proof = self.proofs.last_mut().unwrap();
        while proof.close.is_none() {
            if matches!(p.current(), "}" | "") {
                return fail("open", p.here(), "Missing final `close`");
            }
            if matches!(p.current(), "allow" | ".") {
                proof.offers.read(p)?;
                continue;
            }
            let at = p.here().start;
            let line = p.line()?;
            proof.step(&self.book, line, p.through(at), fuel)?;
        }
        p.expect("}")?;
        // A later rule may use only a fully checked, closed statement.
        self.book.admitted.insert(name, proof.dependencies.clone());
        Ok(())
    }
}
