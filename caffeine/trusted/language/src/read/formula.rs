//! Terms and formulas.
use super::*;

// A short name can stand for a long term, and that for a longer one.
const MEANING: usize = 256;
const WRITTEN_OUT: usize = 262_144;

impl<'a> Reader<'a> {
    pub(super) fn term(&mut self, depth: usize) -> Result<Term<'a, Word<'a>>> {
        if matches!(
            self.current(),
            "not" | "forall" | "exists" | "true" | "false" | "if"
        ) {
            return fail(
                "unsupported",
                self.here(),
                format!("Caffeine does not yet support `{}` here", self.current()),
            );
        }
        if depth >= 40 {
            return fail("unsupported", self.here(), "Term nesting limit exceeded");
        }
        let name = self.name()?;
        let rank = self.heads.get(name).copied();
        // A grouped claim on the following line can follow a bare call.
        let next_claim = rank.is_none_or(|n| n == 0)
            && self.current() == "("
            && self.newline()
            && !self.empty_tuple();
        let args = if self.current() == "(" && !next_claim {
            Some(self.list(|p| p.sum(depth + 1))?)
        } else if rank.is_some() {
            Some(vec![])
        } else if let Some(known) = self.short.iter().find(|known| known.0 == name) {
            let meaning = known.1.clone();
            self.write_out(&meaning)?;
            return Ok(meaning);
        } else if self.strict {
            let span = self.tokens[self.index - 1].clone();
            return fail(
                "invalid",
                span,
                format!("`{name}` means nothing here. Name it on the left side of this line"),
            );
        } else {
            None
        };
        Ok(Term {
            name: name.into(),
            args,
            short: None,
        })
    }

    pub(super) fn write_out(&mut self, meaning: &Term<'a, Word<'a>>) -> Result<()> {
        let size = meaning.size();
        self.written_out += size;
        if size > MEANING || self.written_out > WRITTEN_OUT {
            return fail(
                "unsupported",
                self.through(self.tokens[self.index - 1].start),
                format!("What `{meaning}` stands for is too long to write out"),
            );
        }
        Ok(())
    }

    /// A formula that stops at `implies` or `iff`.
    pub fn side(&mut self) -> Result<Formula<'a, Word<'a>>> {
        self.disjunction(0)
    }

    /// One value, as after `match`.
    pub fn value(&mut self) -> Result<Term<'a, Word<'a>>> {
        self.sum(0)
    }

    pub fn pattern(&mut self, depth: usize) -> Result<Pattern<'a>> {
        let start = self.here().start;
        if depth >= 40 {
            return fail("unsupported", self.here(), "Term nesting limit exceeded");
        }
        if self.whole && self.current().starts_with(|c: char| c.is_ascii_digit()) {
            let message = "A number cannot stand in a heading of `match`. Write an `if` inside";
            return fail("invalid", self.here(), message);
        }
        let name = self.name()?;
        let args = match self.current() {
            "(" => Some(self.list(|p| p.pattern(depth + 1))?),
            _ => None,
        };
        Ok(Pattern {
            name,
            args,
            span: self.through(start),
        })
    }

    // `is` is an ordinary name except before a form.
    fn at_test(&self) -> bool {
        let form = self.current() == "is" && !self.forms.is_empty();
        form && (!self.newline() || self.forms.named(self.next()).is_some())
    }

    fn atom(&mut self) -> Result<Atom<'a, Word<'a>>> {
        let start = self.here().start;
        let left = self.sum(0)?;
        if self.current() == "!" && self.next() == "=" {
            self.index += 2;
            let right = self.sum(0)?;
            let message = format!("Write `not {left} = {right}`");
            return fail("invalid", self.through(start), message);
        }
        if self.whole && self.at_comparison() {
            let sign = self.comparison().unwrap_or("=");
            let right = self.sum(0)?;
            if self.at_comparison() {
                let message = "Write each comparison in full, with its own left side";
                return fail("invalid", self.here(), message);
            }
            Ok(match sign {
                "=" => Atom::Equal(left, right),
                _ => Atom::Predicate(Term::call(sign.into(), vec![left, right])),
            })
        } else if self.eat("=") {
            Ok(Atom::Equal(left, self.term(0)?))
        } else if self.at_test() {
            self.expect("is")?;
            let span = self.here();
            let name = self.name()?;
            let Some(form) = self.forms.named(name) else {
                return fail(
                    "invalid",
                    span,
                    format!("`{name}` is not a form of a data type"),
                );
            };
            let whole = Forms::whole(form, &left);
            self.write_out(&whole)?;
            Ok(Atom::Is(left, whole))
        } else {
            Ok(Atom::Predicate(left))
        }
    }

    fn conjunction(&mut self, depth: usize) -> Result<Formula<'a, Word<'a>>> {
        let mut parts = vec![];
        loop {
            // Keep authored groups for equivalence replacement. Conjunction
            // elimination alone asks for a flat view through Formula::parts.
            parts.push(self.primary(depth)?);
            if !self.eat("and") {
                break;
            }
        }
        Ok(if parts.len() == 1 {
            parts.pop().unwrap()
        } else {
            Formula::And(parts)
        })
    }

    fn primary(&mut self, depth: usize) -> Result<Formula<'a, Word<'a>>> {
        self.deepest = self.deepest.max(depth);
        if depth >= 40 {
            return fail("unsupported", self.here(), "Formula nesting limit exceeded");
        }
        if self.eat("not") {
            let mark = self.mark();
            let inner = self.primary(depth + 1)?;
            self.not_said(mark);
            return Ok(Formula::Not(Box::new(inner)));
        }
        if self.eat("false") {
            return Ok(Formula::False);
        }
        if !self.at_grouped_term() && self.eat("(") {
            let part = self.formula(depth + 1)?;
            self.expect(")")?;
            return Ok(part);
        }
        if self.at_branches() {
            return self.grouped(depth);
        }
        if self.eat("iff") {
            let mark = self.mark();
            self.expect("(")?;
            let left = self.formula(depth + 1)?;
            self.expect(",")?;
            let right = self.formula(depth + 1)?;
            self.expect(")")?;
            self.not_said(mark);
            return Ok(Formula::Iff(Box::new(left), Box::new(right)));
        }
        Ok(Formula::Atomic(self.atom()?))
    }

    fn disjunction(&mut self, depth: usize) -> Result<Formula<'a, Word<'a>>> {
        let mark = self.mark();
        let first = self.conjunction(depth)?;
        if !self.eat("or") {
            return Ok(first);
        }
        let mut parts = vec![first];
        loop {
            parts.push(self.conjunction(depth)?);
            if !self.eat("or") {
                break;
            }
        }
        self.not_said(mark);
        Ok(Formula::Or(parts))
    }

    // R-STEPS-17/21. Implication associates to the right, below "or".
    // Keep mixed or repeated infix equivalences explicitly grouped.
    pub fn formula(&mut self, depth: usize) -> Result<Formula<'a, Word<'a>>> {
        let mark = self.mark();
        let mut tail = self.disjunction(depth)?;
        if self.eat("iff") {
            let right = self.disjunction(depth)?;
            self.not_said(mark);
            self.end_relation()?;
            return Ok(Formula::Iff(Box::new(tail), Box::new(right)));
        }
        let mut heads = Vec::new();
        while self.eat("implies") {
            self.not_said(mark);
            self.suppose(std::slice::from_ref(&tail));
            let from = self.here().start;
            let next = self.next_operand(depth + heads.len(), from)?;
            heads.push(tail);
            tail = next;
        }
        self.forget(heads.len());
        self.end_relation()?;
        for head in heads.into_iter().rev() {
            tail = Formula::Implies(Box::new(head), Box::new(tail));
        }
        Ok(tail)
    }

    // Only another arrow tells us this operand is the head of a
    // grouped tail. Account for its surrounding group without reparsing.
    fn next_operand(&mut self, depth: usize, from: usize) -> Result<Formula<'a, Word<'a>>> {
        let outer = std::mem::take(&mut self.deepest);
        let operand = self.disjunction(depth)?;
        if self.current() == "implies" {
            self.deepest += 1;
            if self.deepest >= 40 {
                return fail(
                    "unsupported",
                    self.through(from),
                    "Formula nesting limit exceeded",
                );
            }
        }
        self.deepest = outer.max(self.deepest);
        Ok(operand)
    }

    pub fn end_relation(&self) -> Result<()> {
        if matches!(self.current(), "implies" | "iff") {
            return fail(
                "unsupported",
                self.here(),
                "Group one side in parentheses, as in `(A implies B) iff C` or `A implies (B iff C)`",
            );
        }
        Ok(())
    }
}
