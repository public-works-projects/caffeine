//! R-STEPS-33. The reader turns a block into a list of branches, each with
//! its heading and what it supposes. `if A { .. } else { .. }` and
//! `cases { A { .. } else { .. } }` give the same list, and so does
//! `match v { F(x) { .. } else { .. } }`, whose headings are equations. All that follows is
//! one mechanism, in `replay/branches.rs`.
use super::patterns::Short;
use super::*;
use crate::replay::Branch;
use caffeine_language::syntax::Formula;
use caffeine_propagator::{Cases, Shape};

pub(super) fn statement<'a>(
    p: &mut Reader<'a>,
    book: &Book<'a>,
    proof: &mut Proof<'a>,
    fuel: &mut usize,
    depth: usize,
) -> Result<()> {
    match p.current() {
        _ if p.at_block() => block(p, book, proof, fuel, depth),
        _ if p.at_let() => {
            let (value, span) = p.let_line(&book.specs[proof.name].params)?;
            proof.short(book, &value, &span)
        }
        "allow" | "." if depth == 0 => proof.offers.read(p),
        "allow" | "." => fail(
            "unsupported",
            p.here(),
            "Write finder settings outside blocks",
        ),
        "decreases" if book.defines() && !p.heads.contains_key("decreases") => fail(
            "invalid",
            p.here(),
            "`decreases` must be the first line of the proof",
        ),
        "terminates" if book.defines() && !p.heads.contains_key("terminates") => {
            let start = p.here().start;
            p.expect("terminates")?;
            let call = p.value()?;
            let span = p.through(start);
            p.end_line()?;
            proof.await_use(book, &call, span)
        }
        "done" if depth > 0 => fail(
            "invalid",
            p.here(),
            "Write one final `done` outside all arms",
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
        return fail("unsupported", p.here(), "Block nesting limit exceeded");
    }
    let start = p.here().start;
    let form = match p.current() {
        "if" => "if",
        "match" => "match",
        _ => "cases",
    };
    let id = proof.begin_block(form, start)?;
    p.expect(form)?;
    let values = match form {
        "match" => book.values(p, proof.name)?,
        _ => vec![],
    };
    if form != "if" {
        p.expect("{")?;
    }
    let mut headings = Headings {
        form,
        failed: vec![],
        cases: Cases {
            values,
            headings: vec![],
        },
    };
    let outer = p.short.len();
    loop {
        let (branch, rest, names, chain) = headings.next(p, book, proof)?;
        proof.enter(id, branch)?;
        p.short.extend(names);
        if chain {
            block(p, book, proof, fuel, depth)?;
        }
        while !chain && !matches!(p.current(), "}" | "") {
            statement(p, book, proof, fuel, depth + 1)?;
        }
        let end = p.close_branch(chain)?;
        proof.seal(end)?;
        p.short.truncate(outer);
        let more = match form {
            "if" => p.current() == "else",
            _ => p.current() != "}",
        };
        if rest || !more {
            break;
        }
    }
    if form != "if" {
        p.expect("}")?;
    }
    if p.current() == "by" {
        let article = if form == "if" { "An" } else { "A" };
        return fail(
            "invalid",
            p.here(),
            format!(
                "{article} `{form}` has its reasons inside, one on each line, and none behind it"
            ),
        );
    }
    if form == "match" {
        proof.blocks[id].cases = Some(headings.cases);
    }
    proof.finish_block(id, p.through(start));
    Ok(())
}

// A heading holds exactly what it says. The word `else` adds that no heading
// above it in the same list holds. The forms of a `match` also bring names.
struct Headings<'a> {
    form: &'static str,
    failed: Vec<Formula<'a>>,
    cases: Cases<'a>,
}

impl<'a> Headings<'a> {
    // Also say whether nothing can follow this branch, and whether it is the
    // rest of an `else if`.
    fn next(
        &mut self,
        p: &mut Reader<'a>,
        book: &Book<'a>,
        proof: &Proof<'a>,
    ) -> Result<(Branch<'a>, bool, Short<'a>, bool)> {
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
        let mut names = vec![];
        if !rest && self.form == "match" {
            let found = book.heading(p, proof.name, &self.cases.values)?;
            let Some(test) = found.test else {
                let advice = match self.failed.is_empty() {
                    true => "Name a form, or leave out this `match`",
                    false => "Write `else { .. }` as the last branch",
                };
                return fail(
                    "invalid",
                    p.through(start),
                    format!("This heading names no form, so it says nothing. {advice}"),
                );
            };
            if otherwise {
                heading.push(' ');
            }
            heading += &found.text;
            self.failed.push(Formula::Not(Box::new(
                test.long(&|name| p.short.iter().any(|known| known.0 == name)),
            )));
            supposes.push(test);
            self.cases.headings.push(found.shapes);
            names = found.names;
        } else if rest {
            let all = vec![Shape::Any; self.cases.values.len()];
            self.cases.headings.push(all);
        } else {
            let test = p.formula(0)?;
            let params = &book.specs[proof.name].params;
            let test = book.signature.formula(&test, params, &p.through(start))?;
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
        let chain = p.open_branch()?;
        let branch = Branch {
            heading,
            heading_span,
            body_span,
            opening: p.through(start),
            supposes,
            names: names.iter().map(|name| name.0).collect(),
        };
        Ok((branch, rest, names, chain))
    }
}
