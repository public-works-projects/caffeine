//! The lines of a proof.
use super::*;

impl<'a> Reader<'a> {
    pub fn line(&mut self) -> Result<Line<'a>> {
        let line = match self.current() {
            // Only for the change from the old word. It can go once nobody
            // writes that any more.
            "close" if !self.heads.contains_key("close") => {
                return fail(
                    "invalid",
                    self.here(),
                    "Write `done`. `close` is the old word for it",
                );
            }
            "done" => {
                self.expect("done")?;
                Line::Close
            }
            "unrestrict"
                if crate::lex::lift_keyword(self.next(), self.heads.contains_key("unrestrict")) =>
            {
                self.expect("unrestrict")?;
                Line::Unrestrict(self.formula(0)?)
            }
            "unpack" => {
                self.expect("unpack")?;
                let formula = self.formula(0)?;
                if self.current() == "by" {
                    return fail(
                        "invalid",
                        self.here(),
                        "unpack takes no by clause. Establish the iff on an earlier line",
                    );
                }
                Line::Unpack(formula)
            }
            "assume" => {
                self.expect("assume")?;
                Line::Assume(self.formula(0)?)
            }
            "use" | "show" | "arith" | "match" | "if" | "induction" => {
                return fail(
                    "unsupported",
                    self.here(),
                    "Caffeine expects `assume F`, `F by rule(args)`, `F by G`, `t = t by refl` or `done`",
                );
            }
            _ => {
                let start = self.here().start;
                let written = self.formula(0)?;
                let span = self.through(start);
                if self.current() == "{" {
                    return fail("invalid", span, "A case belongs in `cases { .. }`");
                }
                if matches!(self.current(), "" | "}") || (self.current() != "by" && self.newline())
                {
                    let message = "This line has no reason. Write `by` and what gives it";
                    return fail("invalid", span, message);
                }
                self.expect("by")?;
                if self.current() == "def"
                    && !self.heads.contains_key("def")
                    && self.heads.contains_key(self.next())
                {
                    let name = self.next();
                    return fail(
                        "invalid",
                        self.here(),
                        format!("Write `by {name}(..)`, without `def`"),
                    );
                }
                if self.at_block() {
                    let block = self.current();
                    return fail(
                        "invalid",
                        self.here(),
                        format!(
                            "Write the block alone, `{block} ..` without `{written} by`. \
                             What every branch shows is lifted out of it"
                        ),
                    );
                }
                let start = self.here().start;
                Line::By(written, self.reason()?, self.through(start))
            }
        };
        self.end_line()?;
        Ok(line)
    }

    // R-STEPS-30. Both abbreviations disappear here. Normalize the
    // written De Morgan form too, retaining the authored pivot grouping.
    fn reason(&mut self) -> Result<Formula<'a>> {
        if self.eat("lem") || self.eat("lnc") {
            self.expect("(")?;
            let pivot = self.formula(0)?;
            self.expect(")")?;
            return Ok(Formula::Or(vec![
                pivot.clone(),
                Formula::Not(Box::new(pivot)),
            ]));
        }
        let first = self.index;
        let mut reason = self.formula(0)?;
        // Only a complete, bare reason denotes the reflexivity rule.
        // Inside a term or formula, refl has its ordinary declared rank.
        if let Formula::Atomic(Atom::Predicate(t)) = &mut reason
            && t.name == "refl"
            && !(first..self.index).any(|at| self.statement_refl(at))
        {
            t.args = None;
        }
        if let Formula::Not(inner) = &reason
            && let Formula::And(parts) = inner.as_ref()
            && let [left, Formula::Not(right)] = parts.as_slice()
            && left == right.as_ref()
        {
            return Ok(Formula::Or(parts.clone()));
        }
        Ok(reason)
    }

    // `refl` with values is a statement of that name. Alone it is always the
    // built-in reason, which cites nothing.
    pub(super) fn statement_refl(&self, at: usize) -> bool {
        let (word, next) = (&self.tokens[at], self.tokens.get(at + 1));
        let ranked = self.heads.get("refl").is_some_and(|&rank| rank > 0);
        let values = |next: &Span| {
            let between = &self.source[word.end..next.start];
            let apart = between.contains(['\n', '\r']) && !ranked;
            &self.source[next.clone()] == "(" && !apart
        };
        &self.source[word.clone()] == "refl" && next.is_some_and(values)
    }

    /// Whether an `if`, `cases` or `match` block starts here. `cases` is
    /// otherwise an ordinary name, and `match` where no data type is declared.
    pub fn at_block(&self) -> bool {
        match self.current() {
            "if" => true,
            "cases" => self.next() == "{",
            "match" => !self.forms.is_empty() && !self.heads.contains_key("match"),
            _ => false,
        }
    }

    pub fn end_line(&self) -> Result<()> {
        if !matches!(self.current(), "" | "}") && !self.newline() {
            return fail("invalid", self.here(), "Expected the end of a proof line");
        }
        Ok(())
    }
}
