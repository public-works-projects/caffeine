//! A proof as it is written: its lines and blocks in order, read without
//! checking anything. The finder needs the shape of the text that follows a
//! refused line too. Whatever it makes of this goes through `check_source`.
use crate::offers::Offers;
use crate::read::Reader;
use crate::syntax::{Atom, Formula, Line, Term};
use crate::{Result, Span, program::Program, replay::Proof};
use std::collections::BTreeMap;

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
    Block {
        arms: Vec<Arm<'a>>,
        span: Span,
    },
}

/// An arm supposes its guard and the denial of each guard before it.
/// An `else` has no guard of its own.
pub struct Arm<'a> {
    pub guard: Option<Formula<'a>>,
    pub body: Body<'a>,
}

impl Body<'_> {
    /// Whether the line at this byte comes right after a block, here or
    /// inside an arm.
    pub(super) fn follows_block(&self, at: usize) -> bool {
        let here = self.items.windows(2).any(|pair| {
            matches!(pair, [Item::Block { .. }, Item::Line { span, .. }] if span.start == at)
        });
        here || self.items.iter().any(|item| match item {
            Item::Block { arms, .. } => arms.iter().any(|arm| arm.body.follows_block(at)),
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
        let body = self.body(&mut reader, 0)?;
        reader.eat("close");
        reader.expect("}")?;
        Ok(body)
    }

    // Replay has already bounded the nesting of whatever it accepted.
    // Text after a refused line has met no such bound.
    fn body(&self, p: &mut Reader<'a>, depth: usize) -> Result<Body<'a>> {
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
                "if" => {
                    let mut arms = vec![];
                    p.expect("if")?;
                    arms.push(self.arm(p, depth)?);
                    if p.current() == "else" {
                        arms.push(self.arm(p, depth)?);
                    }
                    let span = p.through(start);
                    items.push(Item::Block { arms, span });
                }
                "cases" if p.next() == "{" => {
                    let mut arms = vec![];
                    p.expect("cases")?;
                    p.expect("{")?;
                    while p.current() != "}" {
                        arms.push(self.arm(p, depth)?);
                    }
                    p.expect("}")?;
                    let span = p.through(start);
                    items.push(Item::Block { arms, span });
                }
                _ => {
                    let line = p.line()?;
                    items.extend(self.item(line, p.through(start)));
                }
            }
        }
    }

    fn arm(&self, p: &mut Reader<'a>, depth: usize) -> Result<Arm<'a>> {
        let guard = if p.eat("else") {
            None
        } else {
            Some(p.formula(0)?)
        };
        p.expect("{")?;
        let body = self.body(p, depth + 1)?;
        p.expect("}")?;
        Ok(Arm { guard, body })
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
                    span,
                })
            }
            Line::Assume(formula) => Some(Item::Assume { formula, span }),
            Line::Unrestrict(formula) => Some(Item::Lifted { formula, span }),
            Line::Unpack(_) | Line::Close => None,
        }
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
