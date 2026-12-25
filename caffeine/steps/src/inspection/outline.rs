//! A proof as it is written: its lines and blocks in order, read without
//! checking anything. The finder needs the shape of the text that follows a
//! refused line too. Whatever it makes of this goes through `check_source`.
use crate::offers::Offers;
use crate::read::Reader;
use crate::syntax::{Atom, Formula, Line, Term};
use crate::{Result, Span, program::Program, replay::Proof};
use std::collections::{BTreeMap, BTreeSet};

pub struct Body<'a> {
    pub items: Vec<Item<'a>>,
    /// Where another line can go: the closing brace, or the final `close`.
    pub end: usize,
}

pub enum Item<'a> {
    Line {
        formula: Formula<'a>,
        /// The line states the cited rule's instance as a whole.
        whole: bool,
        /// The rule that the line names as its reason.
        rule: Option<&'a str>,
        span: Span,
    },
    Assume {
        formula: Formula<'a>,
        span: Span,
    },
    /// `unrestrict F`: from here F holds without the braces around it.
    Lifted {
        formula: Formula<'a>,
        span: Span,
    },
    /// `F by cases { .. }` is such a block and then the line F, whose
    /// span is that of F in the head.
    Block {
        arms: Vec<Arm<'a>>,
        /// Every arm has to end in the line that follows.
        claimed: bool,
        /// Where another case can go. None after an `else`, which leaves
        /// nothing out.
        slot: Option<usize>,
        span: Span,
    },
}

/// An arm supposes its guard, and after `else` also the denial of each
/// guard before it. A plain `else` has no guard of its own.
pub struct Arm<'a> {
    /// Where its heading starts.
    pub start: usize,
    pub otherwise: bool,
    pub guard: Option<Formula<'a>>,
    pub body: Body<'a>,
}

/// What every case of a block is for, with its place in the head.
type Claim<'a> = (Formula<'a>, Span);

fn line_of<'a>((formula, span): &Claim<'a>) -> Item<'a> {
    Item::Line {
        formula: formula.clone(),
        whole: false,
        rule: None,
        span: span.clone(),
    }
}

// Cases that end a case, for the claim of the block around them.
fn of_claim<'a>(
    arms: Vec<Arm<'a>>,
    span: Span,
    end: usize,
    claim: Option<&Claim<'a>>,
) -> Vec<Item<'a>> {
    let block = Item::Block {
        slot: slot(&arms, end),
        arms,
        claimed: true,
        span,
    };
    std::iter::once(block).chain(claim.map(line_of)).collect()
}

fn slot(arms: &[Arm], end: usize) -> Option<usize> {
    let whole = |arm: &Arm| arm.otherwise && arm.guard.is_none();
    (!arms.last().is_some_and(whole)).then_some(end)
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
    /// Whether new lines in an arm may mend what is refused at this byte:
    /// a case that does not reach its claim, a claim that lacks a case, or
    /// the line after a block.
    pub(super) fn rests_on_arms(&self, at: usize) -> bool {
        let here = self.items.windows(2).any(|pair| {
            matches!(pair, [Item::Block { .. }, Item::Line { span, .. }] if span.start == at)
        });
        here || self.items.iter().any(|item| match item {
            Item::Block {
                arms,
                claimed,
                slot,
                span,
            } => {
                *claimed && slot.is_some() && span.start == at
                    || arms
                        .iter()
                        .any(|arm| *claimed && arm.start == at || arm.body.rests_on_arms(at))
            }
            _ => false,
        })
    }
}

impl Item<'_> {
    pub fn span(&self) -> &Span {
        match self {
            Self::Line { span, .. }
            | Self::Assume { span, .. }
            | Self::Lifted { span, .. }
            | Self::Block { span, .. } => span,
        }
    }
}

impl<'a> Program<'a> {
    pub(super) fn outline(&self, source: &'a str, proof: &Proof<'a>) -> Result<Body<'a>> {
        let mut reader = Reader::new(source)?;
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
        reader.name()?;
        if reader.eat("(") {
            reader.expect(")")?;
        }
        reader.expect("{")?;
        let body = self.body(&mut reader, None, 0)?;
        reader.eat("close");
        reader.expect("}")?;
        Ok(body)
    }

    // Replay has already bounded the nesting of whatever it accepted.
    // Text after a refused line has met no such bound.
    fn body(
        &self,
        p: &mut Reader<'a>,
        claim: Option<&Claim<'a>>,
        depth: usize,
    ) -> Result<Body<'a>> {
        let mut items = vec![];
        if depth > 32 {
            return crate::fail(
                "unsupported",
                p.here(),
                "Steps block nesting limit exceeded",
            );
        }
        loop {
            let start = p.here().start;
            match p.current() {
                "}" | "" | "close" => return Ok(Body { items, end: start }),
                "allow" | "." => Offers::default().read(p)?,
                _ if p.at_block() => items.push(self.block(p, None, depth)?),
                _ if claim.is_some() && p.at_case() => {
                    let arms = self.list(p, claim, depth)?;
                    items.extend(of_claim(arms, p.through(start), p.here().start, claim));
                }
                _ => match p.line()? {
                    Line::ByCases(formula, span) => {
                        let claim = (formula, span);
                        items.push(self.block(p, Some(&claim), depth)?);
                        items.push(line_of(&claim));
                    }
                    line => items.extend(self.item(line, p.through(start))),
                },
            }
        }
    }

    fn block(
        &self,
        p: &mut Reader<'a>,
        claim: Option<&Claim<'a>>,
        depth: usize,
    ) -> Result<Item<'a>> {
        let start = p.here().start;
        let (arms, slot) = if p.eat("if") {
            let mut arms = vec![self.arm(p, claim, depth)?];
            if p.current() == "else" {
                arms.push(self.arm(p, claim, depth)?);
            }
            let slot = slot(&arms, p.through(start).end);
            (arms, slot)
        } else {
            p.expect("cases")?;
            p.expect("{")?;
            let arms = self.list(p, claim, depth)?;
            let slot = slot(&arms, p.here().start);
            p.expect("}")?;
            (arms, slot)
        };
        Ok(Item::Block {
            arms,
            claimed: claim.is_some(),
            slot,
            span: p.through(start),
        })
    }

    fn list(
        &self,
        p: &mut Reader<'a>,
        claim: Option<&Claim<'a>>,
        depth: usize,
    ) -> Result<Vec<Arm<'a>>> {
        let mut arms = vec![];
        while p.current() != "}" {
            arms.push(self.arm(p, claim, depth)?);
        }
        Ok(arms)
    }

    fn arm(&self, p: &mut Reader<'a>, claim: Option<&Claim<'a>>, depth: usize) -> Result<Arm<'a>> {
        let start = p.here().start;
        let otherwise = p.eat("else");
        let guard = match otherwise && p.current() == "{" {
            true => None,
            false => Some(p.formula(0)?),
        };
        p.expect("{")?;
        let body = self.body(p, claim, depth + 1)?;
        p.expect("}")?;
        Ok(Arm {
            start,
            otherwise,
            guard,
            body,
        })
    }

    fn item(&self, line: Line<'a>, span: Span) -> Option<Item<'a>> {
        match line {
            Line::By(formula, reason, _) => {
                let whole = self
                    .cited(&reason)
                    .is_some_and(|rule| rule.same_key(&formula));
                Some(Item::Line {
                    formula,
                    whole,
                    rule: self.named(&reason),
                    span,
                })
            }
            Line::Assume(formula) => Some(Item::Assume { formula, span }),
            Line::Unrestrict(formula) => Some(Item::Lifted { formula, span }),
            Line::Unpack(_) | Line::ByCases(..) | Line::Close => None,
        }
    }

    fn named(&self, reason: &Formula<'a>) -> Option<&'a str> {
        let Formula::Atomic(Atom::Predicate(Term { name, .. })) = reason else {
            return None;
        };
        let rule =
            self.book.specs.contains_key(name) && !self.book.signature.symbols.contains_key(name);
        rule.then_some(*name)
    }

    fn cited(&self, reason: &Formula<'a>) -> Option<Formula<'a>> {
        let Formula::Atomic(Atom::Predicate(Term { name, args })) = reason else {
            return None;
        };
        let rule = self.book.specs.get(name)?;
        let args = args.as_ref()?;
        if args.len() != rule.params.len() || self.book.signature.symbols.contains_key(name) {
            return None;
        }
        let names = rule.params.iter().map(|p| p.name);
        let actuals: BTreeMap<_, _> = names.zip(args).collect();
        rule.statement
            .instantiate(&actuals, &mut 4096, &rule.span)
            .ok()
    }
}
