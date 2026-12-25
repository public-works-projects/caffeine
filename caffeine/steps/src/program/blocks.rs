//! R-STEPS-33. The reader turns a block into a list of branches, each with
//! its heading and what it supposes. `if A { .. } else { .. }` and
//! `cases { A { .. } else { .. } }` give the same list. All that follows is
//! one mechanism, in `replay/branches.rs`.
use super::*;
use crate::replay::Branch;
use crate::syntax::Formula;

pub(super) fn statement<'a>(
    p: &mut Reader<'a>,
    book: &Book<'a>,
    proof: &mut Proof<'a>,
    fuel: &mut usize,
    depth: usize,
) -> Result<()> {
    match p.current() {
        _ if p.at_block() => block(p, book, proof, fuel, depth),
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

fn block<'a>(
    p: &mut Reader<'a>,
    book: &Book<'a>,
    proof: &mut Proof<'a>,
    fuel: &mut usize,
    depth: usize,
) -> Result<()> {
    if depth >= 32 {
        return fail(
            "unsupported",
            p.here(),
            "Steps block nesting limit exceeded",
        );
    }
    let start = p.here().start;
    let form = if p.eat("if") { "if" } else { "cases" };
    let id = proof.begin_block(form, start)?;
    if form == "cases" {
        p.expect("cases")?;
        p.expect("{")?;
    }
    let mut headings = Headings {
        form,
        failed: vec![],
    };
    loop {
        let (branch, rest) = headings.next(p, book, proof)?;
        proof.enter(id, branch)?;
        while !matches!(p.current(), "}" | "") {
            statement(p, book, proof, fuel, depth + 1)?;
        }
        let end = p.here();
        p.expect("}")?;
        proof.seal(end)?;
        let more = match form {
            "if" => p.current() == "else",
            _ => p.current() != "}",
        };
        if rest || !more {
            break;
        }
    }
    if form == "cases" {
        p.expect("}")?;
    }
    proof.finish_block(id, p.through(start));
    Ok(())
}

// A heading holds exactly what it says. The word `else` adds that no heading
// above it in the same list holds. A `match` will read its patterns here,
// with the names that each of them brings.
struct Headings<'a> {
    form: &'static str,
    failed: Vec<Formula<'a>>,
}

impl<'a> Headings<'a> {
    // Also say whether nothing can follow this branch.
    fn next(
        &mut self,
        p: &mut Reader<'a>,
        book: &Book<'a>,
        proof: &Proof<'a>,
    ) -> Result<(Branch<'a>, bool)> {
        let start = p.here().start;
        let otherwise = p.eat("else");
        if otherwise && self.failed.is_empty() {
            return fail("invalid", p.through(start), "Write a guard before else");
        }
        let mut supposes = match otherwise {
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
            supposes.push(test);
        }
        let heading_span = p.through(start);
        let body_span = p.here().start..proof.span.end;
        p.expect("{")?;
        let branch = Branch {
            heading,
            heading_span,
            body_span,
            opening: p.through(start),
            supposes,
        };
        Ok((branch, rest))
    }
}
