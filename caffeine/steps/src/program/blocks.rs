//! Only the proof's final close checks goals. Braces seal local evidence.
use super::*;
use crate::replay::Arm;
use crate::syntax::Formula;

pub(super) fn statement<'a>(
    p: &mut Reader<'a>,
    book: &Book<'a>,
    proof: &mut Proof<'a>,
    fuel: &mut usize,
    depth: usize,
) -> Result<()> {
    match p.current() {
        "if" | "cases" if p.current() == "if" || p.next() == "{" => {
            if depth >= 32 {
                return fail(
                    "unsupported",
                    p.here(),
                    "Steps block nesting limit exceeded",
                );
            }
            let block_id = p.here().start;
            let parent = proof.block_parent(&p.here())?;
            let mut block = Block {
                block_id,
                parent,
                form: if p.eat("if") { "if" } else { "cases" },
                failed: vec![],
            };
            if block.form == "if" {
                block.arm(p, book, proof, fuel, depth)?;
                if p.current() == "else" {
                    block.arm(p, book, proof, fuel, depth)?;
                }
            } else {
                p.expect("cases")?;
                p.expect("{")?;
                loop {
                    let last = block.arm(p, book, proof, fuel, depth)?;
                    if last || p.current() == "}" {
                        break;
                    }
                }
                p.expect("}")?;
            }
            Ok(())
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
            let line = p.line()?;
            proof.step(book, line, p.through(at), fuel)
        }
    }
}

struct Block<'a> {
    block_id: usize,
    parent: usize,
    form: &'static str,
    failed: Vec<Formula<'a>>,
}

impl<'a> Block<'a> {
    fn arm(
        &mut self,
        p: &mut Reader<'a>,
        book: &Book<'a>,
        proof: &mut Proof<'a>,
        fuel: &mut usize,
        depth: usize,
    ) -> Result<bool> {
        let start = p.here().start;
        let otherwise = p.eat("else");
        let mut guards = self.failed.clone();
        let heading = if otherwise {
            if guards.is_empty() {
                return fail("invalid", p.through(start), "Write a guard before else");
            }
            "else".to_owned()
        } else {
            let test = p.formula(0)?;
            if !test.condition() {
                return fail("invalid", p.through(start), "Expected an arm condition");
            }
            book.signature
                .formula(&test, &book.specs[proof.name].params, &p.through(start))?;
            let heading = test.to_string();
            self.failed.push(Formula::Not(Box::new(test.clone())));
            guards.push(test);
            heading
        };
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
        while !matches!(p.current(), "}" | "") {
            statement(p, book, proof, fuel, depth + 1)?;
        }
        let end = p.here().end;
        p.expect("}")?;
        proof.seal(end);
        Ok(otherwise)
    }
}
