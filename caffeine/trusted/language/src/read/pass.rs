//! Passing over parts of a file without reading what they say.
use super::*;

// The reserved words that only a declaration or a proof begins with.
fn begins(word: &str) -> bool {
    matches!(
        word,
        "sort" | "predicate" | "function" | "spec" | "postulate" | "proof"
    )
}

impl<'a> Reader<'a> {
    /// Pass over the proof that begins at this place, however wrong it is. The
    /// words that begin a declaration or a proof are reserved, so one of them
    /// before the last brace shows that the braces do not match. The answer is
    /// where it stands.
    pub fn pass_proof(&mut self, place: usize) -> Option<Span> {
        self.index = place + 1;
        let mut depth = 0_usize;
        loop {
            match self.current() {
                "" => return None,
                word if begins(word) => return Some(self.here()),
                "{" => depth += 1,
                "}" => depth = depth.saturating_sub(1),
                _ => (),
            }
            let end = depth == 0 && self.current() == "}";
            self.index += 1;
            if end {
                return None;
            }
        }
    }

    pub fn proof_end(&self) -> usize {
        let mut depth = 0;
        for (at, span) in self.tokens.iter().enumerate().skip(self.index) {
            match &self.source[span.clone()] {
                word if begins(word) => return self.tokens[at - 1].end,
                "{" => depth += 1,
                "}" if depth == 0 => return span.end,
                "}" => depth -= 1,
                _ => {}
            }
        }
        self.source.len()
    }

    /// Pass over one declaration or proof, and say which kind it is.
    pub fn skip_item(&mut self) -> Result<&'static str> {
        let kind = match self.current() {
            "sort" => "sort",
            "data" => "data",
            "def" => "def",
            "function" | "predicate" => "symbol",
            "postulate" if self.next() != "spec" => "postulate",
            "spec" | "postulate" => "spec",
            "proof" => "proof",
            _ => {
                return fail(
                    "unsupported",
                    self.here(),
                    "Expected a declaration or proof",
                );
            }
        };
        let place = self.index;
        self.index += 1;
        match kind {
            // The proof itself will say if its braces do not match.
            "proof" => _ = self.pass_proof(place),
            "sort" => _ = self.name()?,
            "postulate" => {
                self.name()?;
                if self.empty_tuple() {
                    self.index += 2;
                }
            }
            "symbol" => {
                self.name()?;
                if self.current() == "(" {
                    self.list(Self::name)?;
                }
                if self.eat("->") {
                    self.name()?;
                }
            }
            _ => {
                while !matches!(self.current(), "{" | "") {
                    self.index += 1;
                }
                let mut depth = 0;
                while !self.current().is_empty() {
                    match self.current() {
                        "{" => depth += 1,
                        "}" => depth -= 1,
                        _ => (),
                    }
                    self.index += 1;
                    if depth == 0 {
                        break;
                    }
                }
            }
        }
        Ok(kind)
    }

    /// Whether some `data T {` or `def f` stands outside all braces.
    pub fn declares_data(&self) -> bool {
        let mut depth = 0_usize;
        self.tokens.windows(3).any(|next| {
            let [text, name, brace] = [0, 1, 2].map(|at| &self.source[next[at].clone()]);
            match text {
                "{" => depth += 1,
                "}" => depth = depth.saturating_sub(1),
                _ => (),
            }
            let first = match text {
                "data" => brace == "{",
                "def" => matches!(brace, "(" | "->" | "{" | "decreases"),
                _ => false,
            };
            depth == 0 && first && name.starts_with(crate::lex::word) && !reserved(name)
        })
    }

    /// The names after `by` from here to the end of this proof. Parentheses
    /// around a citation make no difference.
    pub fn cited(&self) -> Vec<(&'a str, Span)> {
        let end = self.proof_end();
        let own = self.tokens[self.index..].iter();
        let own: Vec<_> = own.take_while(|span| span.start < end).collect();
        let text = |span: &Span| &self.source[span.clone()];
        let mut cited = vec![];
        for (at, _) in own
            .iter()
            .enumerate()
            .filter(|(_, span)| text(span) == "by")
        {
            let place = (at + 1..own.len()).find(|&place| text(own[place]) != "(");
            if let Some(place) = place
                && (text(own[place]) != "refl" || self.statement_refl(self.index + place))
            {
                cited.push((text(own[place]), own[place].clone()));
            }
        }
        cited
    }

    /// Whether some proof cites a statement that is not proved yet, but
    /// declared somewhere in this file. Then, whether a statement has
    /// several proofs, or a postulate and a proof.
    pub fn cites_below(&mut self) -> (bool, bool) {
        let start = self.index;
        let mut declared = std::collections::BTreeSet::new();
        // Where each proof begins, and each statement that is assumed.
        let mut stands = vec![];
        let mut depth = 0_usize;
        for at in 0..self.tokens.len().saturating_sub(1) {
            let text = |at: usize| &self.source[self.tokens[at].clone()];
            match text(at) {
                "{" => depth += 1,
                "}" => depth = depth.saturating_sub(1),
                word if begins(word) => depth = 0,
                _ => (),
            }
            match text(at) {
                _ if depth > 0 => (),
                "spec" => _ = declared.insert(text(at + 1)),
                "postulate" if text(at + 1) != "spec" => stands.push((text(at + 1), None)),
                "postulate" if at + 2 < self.tokens.len() => stands.push((text(at + 2), None)),
                "proof" => {
                    let place = (at + 2).min(self.tokens.len() - 1);
                    stands.push((text(at + 1), Some(place)));
                }
                _ => (),
            }
        }
        let mut known = std::collections::BTreeSet::new();
        // A postulate after a proof is refused where it stands.
        let mut seen = std::collections::BTreeSet::new();
        let again = stands.iter().filter(|one| !seen.insert(one.0));
        let again: Vec<_> = again.map(|one| one.1.is_some()).collect();
        let several = !again.is_empty() && again.iter().all(|proof| *proof);
        let below = stands.into_iter().any(|(name, proof)| {
            let below = proof.is_some_and(|place| {
                self.index = place;
                self.eat("(");
                self.eat(")");
                let braced = self.eat("{");
                let mut cited = self.cited().into_iter().map(|one| one.0);
                braced && cited.any(|n| n != name && declared.contains(n) && !known.contains(n))
            });
            known.insert(name);
            below
        });
        self.index = start;
        (below, several)
    }
}
