//! A proof as it is written: its lines and blocks in order, read without
//! checking anything. The finder needs the shape of the text that follows a
//! refused line too. Whatever it makes of this goes through `check_source`.
use crate::View;
use caffeine_language::read::Reader;
use caffeine_language::syntax::{Atom, Formula, Line, Term};
use caffeine_language::types::{Type, Word};
use caffeine_language::{Result, Span};
use caffeine_proofs::offers::Offers;
use caffeine_proofs::replay::Proof;
use std::collections::{BTreeMap, BTreeSet};

pub struct Body<'a> {
    pub items: Vec<Item<'a>>,
    /// Where another line can go: the closing brace, or the final `done`.
    pub end: usize,
}

pub enum Item<'a> {
    Line {
        formula: Formula<'a, Word<'a>>,
        /// The line states the cited rule's instance as a whole.
        whole: bool,
        /// The rule that the line names as its reason.
        rule: Option<&'a str>,
        reason: Formula<'a, Word<'a>>,
        span: Span,
    },
    Assume {
        formula: Formula<'a, Word<'a>>,
        span: Span,
    },
    /// `unrestrict F`: from here F holds without the braces around it.
    Lifted {
        formula: Formula<'a, Word<'a>>,
        span: Span,
    },
    /// What every arm says holds after it, if the headings leave nothing out.
    Block {
        arms: Vec<Arm<'a>>,
        /// Where another case can go. None after an `else`, which leaves
        /// nothing out, and after a lone `if`, which need not be more.
        slot: Option<usize>,
        /// The values of a `match`, whose headings are equations.
        values: Vec<Term<'a>>,
        /// Where an `else` can go, after a lone `if`.
        other: Option<usize>,
        span: Span,
    },
}

/// An arm supposes its guard, and after `else` also the denial of each
/// guard before it. A plain `else` has no guard of its own.
pub struct Arm<'a> {
    /// Where its heading starts.
    pub start: usize,
    pub otherwise: bool,
    pub guard: Option<Formula<'a, Word<'a>>>,
    /// What the names in the heading of a `match` are short for.
    pub names: Vec<(&'a str, Term<'a, Word<'a>>)>,
    pub body: Body<'a>,
}

impl<'a> Body<'a> {
    /// The rules that its lines name, also those inside blocks.
    pub fn rules(&self) -> BTreeSet<&'a str> {
        let rules = self.items.iter().flat_map(|item| match item {
            Item::Line { rule, .. } => rule.iter().copied().collect(),
            Item::Block { arms, .. } => arms.iter().flat_map(|arm| arm.body.rules()).collect(),
            _ => BTreeSet::new(),
        });
        rules.collect()
    }
}

impl Body<'_> {
    /// Whether new lines in an arm may mend what is refused at this byte: a
    /// line that may rest on what the arms of a block above it share, or one
    /// in an arm that may rest on a finished arm above.
    pub(super) fn rests_on_arms(&self, at: usize) -> bool {
        let mut blocks = 0;
        self.items.iter().enumerate().any(|(i, item)| match item {
            Item::Block { arms, .. } => {
                blocks = i + 1;
                let mut arms = arms.iter().enumerate();
                arms.any(|(n, arm)| n > 0 && arm.body.says(at) || arm.body.rests_on_arms(at))
            }
            item => {
                let here = blocks > 0 && item.span().start == at;
                here && (blocks == i || item.cites_a_fact())
            }
        })
    }

    fn says(&self, at: usize) -> bool {
        self.items.iter().any(|item| match item {
            Item::Block { arms, .. } => arms.iter().any(|arm| arm.body.says(at)),
            item => item.span().start == at,
        })
    }
}

impl Item<'_> {
    /// Not a rule, nor `lem(X)` or `lnc(X)`.
    fn cites_a_fact(&self) -> bool {
        let Self::Line { rule, reason, .. } = self else {
            return false;
        };
        // The reader has already spelled both forms out as `X or not X`.
        let form = matches!(reason, Formula::Or(sides)
            if matches!(&sides[..], [x, Formula::Not(y)] if x == &**y));
        rule.is_none() && !form
    }

    pub fn span(&self) -> &Span {
        match self {
            Self::Line { span, .. }
            | Self::Assume { span, .. }
            | Self::Lifted { span, .. }
            | Self::Block { span, .. } => span,
        }
    }
}

impl<'a> View<'_, 'a> {
    pub(super) fn outline(&self, source: &'a str, proof: &Proof<'a>) -> Result<Body<'a>> {
        let mut reader = Reader::new(source)?;
        reader.forms = self.book.signature.forms.clone();
        reader.seek(proof.span.start);
        let symbols = self.book.signature.symbols.iter();
        reader
            .heads
            .extend(symbols.map(|(&name, rank)| (name, rank.inputs.len())));
        let specs = self.book.specs.iter();
        reader
            .heads
            .extend(specs.map(|(&name, spec)| (name, spec.params.len())));
        reader.expect("proof")?;
        reader.proof_head()?;
        if reader.eat("(") {
            reader.expect(")")?;
        }
        reader.expect("{")?;
        let body = self.body(&mut reader, 0)?;
        reader.eat("done");
        reader.expect("}")?;
        Ok(body)
    }

    // Replay has already bounded the nesting of whatever it accepted.
    // Text after a refused line has met no such bound.
    fn body(&self, p: &mut Reader<'a>, depth: usize) -> Result<Body<'a>> {
        let mut items = vec![];
        if depth > 32 {
            return caffeine_language::fail(
                "unsupported",
                p.here(),
                "Block nesting limit exceeded",
            );
        }
        loop {
            let start = p.here().start;
            match p.current() {
                "}" | "" | "done" => return Ok(Body { items, end: start }),
                "allow" | "." => Offers::default().read(p)?,
                _ if p.at_let() => {
                    let name = self.proofs.last().expect("the open proof").name;
                    p.let_line(&self.book.specs[name].params)?;
                }
                _ if p.at_block() => items.push(self.block(p, depth)?),
                _ => {
                    let line = p.line()?;
                    items.extend(self.item(line, p.through(start)));
                }
            }
        }
    }

    fn block(&self, p: &mut Reader<'a>, depth: usize) -> Result<Item<'a>> {
        let start = p.here().start;
        let mut arms = vec![];
        let mut slot = None;
        let mut other = None;
        let mut matched = vec![];
        let whole = |arm: &Arm| arm.otherwise && arm.guard.is_none();
        if p.eat("if") {
            arms.push(self.arm(p, depth, None)?);
            if p.current() == "else" {
                arms.push(self.arm(p, depth, None)?);
            } else {
                other = Some(p.through(start).end);
            }
        } else if p.eat("match") {
            let proof = self.proofs.last().expect("the open proof").name;
            let values = self.book.values(p, proof)?;
            p.expect("{")?;
            while p.current() != "}" {
                arms.push(self.arm(p, depth, Some((proof, &values)))?);
            }
            slot = (!arms.last().is_some_and(whole)).then_some(p.here().start);
            matched = values.into_iter().map(|value| value.0).collect();
            p.expect("}")?;
        } else {
            p.expect("cases")?;
            p.expect("{")?;
            while p.current() != "}" {
                arms.push(self.arm(p, depth, None)?);
            }
            slot = (!arms.last().is_some_and(whole)).then_some(p.here().start);
            p.expect("}")?;
        }
        Ok(Item::Block {
            arms,
            slot,
            other,
            values: matched,
            span: p.through(start),
        })
    }

    /// `values` are those of a `match`, with the name of the proof.
    fn arm(
        &self,
        p: &mut Reader<'a>,
        depth: usize,
        values: Option<(&str, &[(Term<'a>, Type<'a>)])>,
    ) -> Result<Arm<'a>> {
        let start = p.here().start;
        let otherwise = p.eat("else");
        let mut names = vec![];
        let guard = match (otherwise && matches!(p.current(), "{" | "if"), values) {
            (true, _) => None,
            (false, None) => Some(p.formula(0)?),
            (false, Some((proof, values))) => {
                let heading = self.book.heading(p, proof, values)?;
                names = heading.names;
                heading.test.map(|test| test.bare())
            }
        };
        let chain = p.open_branch()?;
        let outer = p.short.len();
        p.short.extend(names.iter().cloned());
        let body = match chain {
            true => Body {
                items: vec![self.block(p, depth)?],
                end: p.here().start,
            },
            false => self.body(p, depth + 1)?,
        };
        p.short.truncate(outer);
        p.close_branch(chain)?;
        Ok(Arm {
            start,
            otherwise,
            guard,
            names,
            body,
        })
    }

    fn item(&self, line: Line<'a>, span: Span) -> Option<Item<'a>> {
        match line {
            Line::By(formula, reason, _) => {
                let whole = self
                    .cited(&reason)
                    .zip(self.typed(&formula))
                    .is_some_and(|(rule, formula)| rule.same_key(&formula));
                Some(Item::Line {
                    formula,
                    whole,
                    rule: self.named(&reason),
                    reason,
                    span,
                })
            }
            Line::Assume(formula) => Some(Item::Assume { formula, span }),
            Line::Unrestrict(formula) => Some(Item::Lifted { formula, span }),
            Line::Unpack(_) | Line::Close | Line::Count(..) => None,
        }
    }

    fn typed(&self, formula: &Formula<'a, Word<'a>>) -> Option<Formula<'a>> {
        let locals = &self.book.specs[self.proofs.last()?.name].params;
        (self.book.signature).formula(formula, locals, &(0..0)).ok()
    }

    fn named(&self, reason: &Formula<'a, Word<'a>>) -> Option<&'a str> {
        let Formula::Atomic(Atom::Predicate(Term { name, .. })) = reason else {
            return None;
        };
        let name = name.text();
        let rule =
            self.book.specs.contains_key(name) && !self.book.signature.symbols.contains_key(name);
        rule.then_some(name)
    }

    fn cited(&self, reason: &Formula<'a, Word<'a>>) -> Option<Formula<'a>> {
        let Formula::Atomic(Atom::Predicate(Term { name, args, .. })) = reason else {
            return None;
        };
        let name = name.text();
        let rule = self.book.specs.get(name)?;
        let args = args.as_ref()?;
        if args.len() != rule.params.len() || self.book.signature.symbols.contains_key(name) {
            return None;
        }
        let locals = &self.book.specs[self.proofs.last()?.name].params;
        let typed = |arg| self.book.signature.sort_of(arg, locals, &rule.span);
        let args = args.iter().map(typed).collect::<Result<Vec<_>>>().ok()?;
        let names = rule.params.iter().map(|p| p.name);
        let actuals: BTreeMap<_, _> = names.zip(args.iter().map(|arg| &arg.0)).collect();
        rule.statement
            .instantiate(&actuals, &mut 4096, &rule.span)
            .ok()
    }
}
