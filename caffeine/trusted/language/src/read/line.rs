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
                if let Some(counting) = self.counting()? {
                    Line::Count(written, counting, self.through(start))
                } else {
                    Line::By(written, self.reason()?, self.through(start))
                }
            }
        };
        self.end_line()?;
        Ok(line)
    }

    // R-STEPS-30. Both abbreviations disappear here. Normalize the
    // written De Morgan form too, retaining the authored pivot grouping.
    fn reason(&mut self) -> Result<Formula<'a, Word<'a>>> {
        if self.eat("lem") || self.eat("lnc") {
            self.expect("(")?;
            let pivot = self.formula(0)?;
            self.expect(")")?;
            return Ok(Formula::Or(vec![
                pivot.clone(),
                Formula::Not(Box::new(pivot)),
            ]));
        }
        if self.cites_function(self.index) {
            let (name, start) = (self.proved(self.index), self.here().start);
            self.index += 1;
            let Formula::Atomic(Atom::Predicate(call)) = self.formula(0)? else {
                let message = format!("Write `by {name}(..)`, with a value for each input");
                return fail("invalid", self.through(start), message);
            };
            return Ok(Formula::Atomic(Atom::Predicate(Term {
                name: name.into(),
                ..call
            })));
        }
        let first = self.index;
        let mut reason = self.formula(0)?;
        // Only a complete, bare reason denotes the reflexivity rule.
        // Inside a term or formula, refl has its ordinary declared rank.
        if let Formula::Atomic(Atom::Predicate(t)) = &mut reason
            && t.name.text() == "refl"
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

    /// Whether `let m = ..` stands here. No other line begins like that.
    pub fn at_let(&self) -> bool {
        self.current() == "let"
            && self.next().starts_with(crate::lex::word)
            && self.text(self.index + 2) == "="
    }

    /// `let m = v`. From here to the end of the branch or proof m is short for
    /// v, like a name that a heading gives. The rules never hear of it. What
    /// it stands for is written out in full, and that is counted.
    pub fn let_line(&mut self, inputs: &[Parameter<'a>]) -> Result<(Term<'a, Word<'a>>, Span)> {
        let start = self.here().start;
        self.expect("let")?;
        let (own, name) = (self.here(), self.name()?);
        let taken = self.heads.contains_key(name)
            || self.forms.is_type(name)
            || inputs.iter().any(|input| input.name == name)
            || self.short.iter().any(|known| known.0 == name);
        if taken || name == "_" {
            let message = format!("`{name}` already means something here. Choose a new name");
            return fail("invalid", own, message);
        }
        self.expect("=")?;
        let mut meaning = self.value()?;
        let span = self.through(start);
        if self.current() == "by" {
            let message = "A `let` only gives a name to a value. It has no reason";
            return fail("invalid", self.here(), message);
        }
        self.end_line()?;
        self.write_out(&meaning)?;
        meaning.short = Some(name);
        self.short.push((name, meaning.clone()));
        Ok((meaning, span))
    }

    /// Open a branch. `else if A { .. }` is `else { if A { .. } }`: that branch
    /// has no braces, holds one block, and ends with it. The answer is whether
    /// it is one. A list of cases is long and not deep, so it has its own limit.
    pub fn open_branch(&mut self) -> Result<bool> {
        let chain = self.current() == "if" && self.index > 0 && self.text(self.index - 1) == "else";
        if !chain {
            self.expect("{")?;
        } else if self.chained == 200 {
            return fail(
                "unsupported",
                self.here(),
                "Too many `else if` in one block",
            );
        }
        self.chained += usize::from(chain);
        Ok(chain)
    }

    /// Close it, and say where its last brace stands.
    pub fn close_branch(&mut self, chain: bool) -> Result<Span> {
        if !chain {
            self.expect("}")?;
        }
        self.chained -= usize::from(chain);
        Ok(self.tokens[self.index - 1].clone())
    }

    /// Whether an `if`, `cases` or `match` block starts here. `cases` is
    /// otherwise an ordinary name, and `match` where no data type is declared.
    pub fn at_block(&self) -> bool {
        match self.current() {
            "cases" => self.next() == "{",
            _ => self.at_branches(),
        }
    }

    pub fn end_line(&self) -> Result<()> {
        if !matches!(self.current(), "" | "}") && !self.newline() {
            return fail("invalid", self.here(), "Expected the end of a proof line");
        }
        Ok(())
    }
}
