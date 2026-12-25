//! R-STEPS-33. A block holds exactly its heading. The word `else` adds that
//! no heading above it in the same list holds. A finished block is its
//! implication, also for the blocks below. `F by cases { .. }` means those
//! blocks and then `F by` the `or` of their headings.
use super::*;
use crate::replay::{Arm, Written};
use crate::syntax::{Formula, Line};

pub(super) fn statement<'a>(
    p: &mut Reader<'a>,
    book: &Book<'a>,
    proof: &mut Proof<'a>,
    fuel: &mut usize,
    depth: usize,
) -> Result<()> {
    match p.current() {
        _ if p.at_block() => {
            let mut block = Block::new(p, proof, None, depth)?;
            block.read(p, book, proof, fuel)
        }
        "allow" | "." if depth == 0 => proof.offers.read(p),
        "allow" | "." => fail(
            "unsupported",
            p.here(),
            "Write finder settings outside blocks",
        ),
        "close" if depth > 0 => fail(
            "invalid",
            p.here(),
            "Write one final close outside all arms",
        ),
        _ => {
            let at = p.here().start;
            match p.line()? {
                Line::ByCases(claim, span) => {
                    let params = &book.specs[proof.name].params;
                    book.signature.formula(&claim, params, &span)?;
                    let mut block = Block::new(p, proof, Some((&claim, &span)), depth)?;
                    let word = p.here();
                    block.read(p, book, proof, fuel)?;
                    p.end_line()?;
                    block.conclude(p, book, proof, fuel, (at, word))
                }
                line => proof.step(book, line, p.through(at), fuel),
            }
        }
    }
}

struct Block<'c, 'a> {
    block_id: usize,
    parent: usize,
    form: &'static str,
    depth: usize,
    // What every case must give, if the block is a reason.
    claim: Option<(&'c Formula<'a>, &'c Span)>,
    failed: Vec<Formula<'a>>,
    arms: Vec<usize>,
}

impl<'c, 'a> Block<'c, 'a> {
    fn new(
        p: &Reader<'a>,
        proof: &mut Proof<'a>,
        claim: Option<(&'c Formula<'a>, &'c Span)>,
        depth: usize,
    ) -> Result<Self> {
        if depth >= 32 {
            return fail(
                "unsupported",
                p.here(),
                "Steps block nesting limit exceeded",
            );
        }
        let block_id = p.here().start;
        let form = if p.current() == "if" { "if" } else { "cases" };
        let parent = proof.block_parent(&p.here())?;
        proof.blocks.push(Written {
            id: block_id,
            form,
            claim: claim.map(|(claim, span)| (claim.clone(), span.clone())),
            end: None,
        });
        Ok(Self {
            block_id,
            parent,
            form,
            depth,
            claim,
            failed: vec![],
            arms: vec![],
        })
    }

    fn read(
        &mut self,
        p: &mut Reader<'a>,
        book: &Book<'a>,
        proof: &mut Proof<'a>,
        fuel: &mut usize,
    ) -> Result<()> {
        if p.eat("if") {
            self.arm(p, book, proof, fuel)?;
            if p.current() == "else" {
                self.arm(p, book, proof, fuel)?;
            }
        } else {
            p.expect("cases")?;
            p.expect("{")?;
            self.list(p, book, proof, fuel)?;
            p.expect("}")?;
        }
        self.finish(p, proof);
        Ok(())
    }

    fn finish(&self, p: &Reader<'a>, proof: &mut Proof<'a>) {
        let mut blocks = proof.blocks.iter_mut().rev();
        if let Some(block) = blocks.find(|block| block.id == self.block_id) {
            block.end = Some(p.through(self.block_id).end);
        }
    }

    fn list(
        &mut self,
        p: &mut Reader<'a>,
        book: &Book<'a>,
        proof: &mut Proof<'a>,
        fuel: &mut usize,
    ) -> Result<()> {
        loop {
            let last = self.arm(p, book, proof, fuel)?;
            if last || p.current() == "}" {
                return Ok(());
            }
        }
    }

    // Say whether nothing can follow this case.
    fn arm(
        &mut self,
        p: &mut Reader<'a>,
        book: &Book<'a>,
        proof: &mut Proof<'a>,
        fuel: &mut usize,
    ) -> Result<bool> {
        let start = p.here().start;
        let otherwise = p.eat("else");
        if otherwise && self.failed.is_empty() {
            return fail("invalid", p.through(start), "Write a guard before else");
        }
        let mut guards = match otherwise {
            true => self.failed.clone(),
            false => vec![],
        };
        let rest = otherwise && (self.form == "if" || p.current() == "{");
        let mut heading = if otherwise { "else" } else { "" }.to_owned();
        if !rest {
            let test = p.formula(0)?;
            let params = &book.specs[proof.name].params;
            book.signature.formula(&test, params, &p.through(start))?;
            if self.form == "cases" && p.current() == "by" {
                return fail(
                    "invalid",
                    p.through(start),
                    "Only a case can stand here, a condition and then `{ .. }`",
                );
            }
            if otherwise {
                heading.push(' ');
            }
            heading += &test.to_string();
            self.failed.push(Formula::Not(Box::new(test.clone())));
            guards.push(test);
        }
        let heading_span = p.through(start);
        let body_span = p.here().start..proof.span.end;
        p.expect("{")?;
        let arm = Arm {
            block_id: self.block_id,
            form: self.form,
            heading,
            heading_span,
            body_span,
            guards: vec![],
            end: None,
        };
        proof.enter(self.parent, arm, guards, p.through(start))?;
        self.arms.push(proof.scopes.len() - 1);
        while !matches!(p.current(), "}" | "") {
            if self.claim.is_some() && !p.at_block() && p.at_case() {
                self.further(p, book, proof, fuel)?;
                break;
            }
            statement(p, book, proof, fuel, self.depth + 1)?;
        }
        let end = p.here();
        p.expect("}")?;
        if let Some((claim, _)) = self.claim {
            proof.end_case(claim, &end)?;
        }
        proof.seal(end)?;
        Ok(rest)
    }

    // A case can end in cases of its own, for the same claim.
    fn further(
        &self,
        p: &mut Reader<'a>,
        book: &Book<'a>,
        proof: &mut Proof<'a>,
        fuel: &mut usize,
    ) -> Result<()> {
        let word = p.here();
        let mut block = Block::new(p, proof, self.claim, self.depth + 1)?;
        block.list(p, book, proof, fuel)?;
        block.finish(p, proof);
        block.conclude(p, book, proof, fuel, (word.start, word))
    }

    // The line that the block stands for.
    fn conclude(
        &self,
        p: &Reader<'a>,
        book: &Book<'a>,
        proof: &mut Proof<'a>,
        fuel: &mut usize,
        (at, word): (usize, Span),
    ) -> Result<()> {
        let claim = self.claim.expect("a claim").0.clone();
        let mut cases: Vec<_> = self.arms.iter().map(|&arm| proof.path(arm)).collect();
        let cases = match cases.len() {
            1 => cases.remove(0),
            _ => Formula::Or(cases),
        };
        let line = Line::By(claim, cases.clone(), p.through(self.block_id));
        proof
            .step(book, line, p.through(at), fuel)
            .map_err(|error| proof.missing_case(self.parent, &cases, word, error))
    }
}
