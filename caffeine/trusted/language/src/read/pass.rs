//! Passing over parts of a file without reading what they say.
use super::*;

// The words that each kind of declaration begins with, and proofs.
const RESERVED: [&str; 6] = [
    "sort",
    "predicate",
    "function",
    "spec",
    "postulate",
    "proof",
];

/// A declaration or a proof, as words. Those behind `by` stand in both lists.
/// The head of a proof is left out.
pub struct Item<'a> {
    pub name: &'a str,
    pub words: Vec<&'a str>,
    pub cited: Vec<&'a str>,
}

impl<'a> Reader<'a> {
    // The word at this place, or nothing behind the end.
    pub(super) fn text(&self, at: usize) -> &'a str {
        self.tokens
            .get(at)
            .map_or("", |span| &self.source[span.clone()])
    }

    // Whether a declaration or a proof begins here, and nothing else can.
    // `data` and `def` are ordinary names, but no line of a proof has two
    // names side by side, unless it says `by def`, which has its own message, or
    // it ends a list of `allow` and the next line begins.
    pub(super) fn begins(&self, at: usize) -> bool {
        let [word, name, brace] = [0, 1, 2].map(|more| self.text(at + more));
        let named = || name.starts_with(crate::lex::word) && !reserved(name);
        let cited = at
            .checked_sub(1)
            .is_some_and(|before| matches!(self.text(before), "by" | "("));
        match word {
            "data" => brace == "{" && named() && !self.allowed(at),
            "def" if name == "spec" => true,
            // The old way to write it, as in `no_item`.
            "def" => {
                matches!(brace, "(" | "->" | "{" | "decreases")
                    && named()
                    && !cited
                    && !self.allowed(at)
            }
            word => RESERVED.contains(&word),
        }
    }

    // Whether this word stands in the list of `allow`.
    fn allowed(&self, at: usize) -> bool {
        let mut words = (0..at).rev().map(|before| self.text(before));
        let mut comma = false;
        words.find(|word| {
            comma = !comma;
            !(comma && *word == "," || !comma && word.starts_with(crate::lex::word))
        }) == Some("allow")
    }

    /// Where neither a declaration nor a proof begins.
    pub fn no_item<T>(&self) -> Result<T> {
        // Only for the change to `def spec`. It can go once nobody writes
        // `def f(..)` any more.
        if self.current() == "def" && self.next().starts_with(crate::lex::word) {
            let name = self.next();
            let message = format!(
                "Write `def spec`. Its function has a line of its own: `function {name}(..) -> ..`, \
                 or `predicate {name}(..)`, and then `def spec {name}(..) {{ match .. }}`, or one \
                 `def spec` for each case"
            );
            return fail("invalid", self.here(), message);
        }
        fail(
            "unsupported",
            self.here(),
            "Expected a declaration or proof. Nothing from here on was checked",
        )
    }

    // The brace that closes the outermost one, from here on with so many open.
    // If something else begins before it, or the file ends, the braces do not
    // match. Then the error is where that shows.
    fn closing(&self, from: usize, mut open: usize) -> std::result::Result<usize, usize> {
        for at in from..self.tokens.len() {
            match self.text(at) {
                "{" => open += 1,
                "}" if open <= 1 => return Ok(at),
                "}" => open -= 1,
                "" => return Err(at),
                _ if self.begins(at) => return Err(at),
                _ => (),
            }
        }
        Err(self.tokens.len())
    }

    // Where each declaration and proof begins. Braces that do not match go no
    // further than that.
    fn items(&self) -> impl Iterator<Item = usize> {
        let mut from = 0;
        std::iter::from_fn(move || {
            let at = (from..self.tokens.len()).find(|&at| self.begins(at))?;
            from = match self.closing(at + 1, 0) {
                Ok(end) => end + 1,
                Err(next) => next,
            };
            Some(at)
        })
    }

    /// The statements that have a proof somewhere in the text, however wrong.
    pub fn with_proof(&self) -> impl Iterator<Item = &'a str> {
        let proofs = self.items().filter(|&at| self.text(at) == "proof");
        proofs.map(|at| self.proved(at + 1))
    }

    /// Each declaration and proof, but for the types.
    pub fn items_named(&mut self) -> Vec<Item<'a>> {
        let here = self.index;
        let starts: Vec<_> = self.items().collect();
        let ends = starts.iter().skip(1).copied().chain([self.tokens.len()]);
        let mut items = vec![];
        for (&at, end) in starts.iter().zip(ends) {
            let (mut first, mut name) = (at, self.text(at + 1));
            match self.text(at) {
                "sort" | "data" => continue,
                "proof" => {
                    name = self.proved(at + 1);
                    let brace = (at..end).find(|&at| self.text(at) == "{");
                    first = brace.unwrap_or(end);
                }
                _ if name == "spec" => name = self.text(at + 2),
                _ => (),
            }
            let cited = match self.text(at) {
                "proof" if first < end => {
                    self.index = first + 1;
                    self.cited().into_iter().map(|one| one.0).collect()
                }
                _ => vec![],
            };
            let words = (first..end).map(|at| self.text(at)).collect();
            items.push(Item { name, words, cited });
        }
        self.index = here;
        items
    }

    /// Pass over the proof that begins at this place, however wrong it is. If
    /// something else begins before its last brace, the answer is where.
    pub fn pass_proof(&mut self, place: usize) -> Option<Span> {
        match self.closing(place + 1, 0) {
            Ok(end) => {
                self.index = end + 1;
                None
            }
            Err(next) => {
                self.index = next;
                (!self.current().is_empty()).then(|| self.here())
            }
        }
    }

    /// Where the proof ends whose lines stand here.
    pub fn proof_end(&self) -> usize {
        match self.closing(self.index, 1) {
            Ok(end) => self.tokens[end].end,
            Err(next) if self.text(next).is_empty() => self.source.len(),
            Err(next) => self.tokens[next - 1].end,
        }
    }

    /// Pass over one declaration or proof, and say which kind it is.
    pub fn skip_item(&mut self) -> Result<&'static str> {
        let kind = match self.current() {
            "sort" => "sort",
            "data" => "data",
            "def" if self.next() == "spec" => "def",
            "function" | "predicate" => "symbol",
            "postulate" if self.next() != "spec" => "postulate",
            "spec" | "postulate" => "spec",
            "proof" => "proof",
            _ => return self.no_item(),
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
                    self.list(Self::input)?;
                }
                if self.eat("->") {
                    self.name()?;
                }
                if self.decreases() {
                    self.skip_measure()?;
                }
            }
            _ => {
                // A lack of braces is said when it is read.
                let ends = |p: &Self| p.current().is_empty() || p.begins(p.index);
                if self.current() == "spec" {
                    self.index += 1;
                }
                while self.current() != "{" && !ends(self) {
                    self.index += 1;
                }
                self.index = match self.closing(self.index, 0) {
                    Ok(end) => end + 1,
                    Err(next) => next,
                };
            }
        }
        Ok(kind)
    }

    // The words after `decreases`, as `Measure` reads them.
    fn skip_measure(&mut self) -> Result<()> {
        loop {
            if self.whole {
                self.value()?;
            } else {
                self.name()?;
                if self.current() == "(" {
                    self.list(Self::name)?;
                }
            }
            if !self.eat(",") {
                break;
            }
        }
        if self.eat("rank") {
            self.number();
        }
        Ok(())
    }

    /// Whether some `data T {` or `def spec` stands here, even if a brace before
    /// it is missing.
    pub fn declares_data(&self) -> bool {
        let typed = |at| matches!(self.text(at), "data" | "def");
        self.items().any(typed)
    }

    /// Whether a proof may count down a whole number. A file that has something
    /// called `decreases` keeps its meaning.
    pub fn counts(&self) -> bool {
        let decreases = |at| self.text(at) == "decreases";
        let first = |at| (at..self.tokens.len()).find(|&at| self.text(at) == "{");
        let starts = |at| first(at).is_some_and(|brace| decreases(brace + 1));
        self.whole
            && !self
                .items()
                .any(|at| decreases(at + 1) || decreases(at + 2))
            && self
                .items()
                .any(|at| self.text(at) == "proof" && starts(at))
    }

    /// The names that may be declared from here on: each word of the line that
    /// stands here, and what the declarations below it name.
    pub fn names_below(&self) -> std::collections::BTreeSet<&'a str> {
        let mut names = std::collections::BTreeSet::new();
        let (mut line, mut data) = (true, false);
        for at in self.index..self.tokens.len() {
            let begins = self.begins(at);
            line &= at == self.index || !begins;
            data = self.text(at) == "data" && begins || data && self.text(at) != "}" && !begins;
            let after = at.checked_sub(1).is_some_and(|before| self.begins(before));
            let word = self.text(at);
            if (line || data || after) && word.starts_with(crate::lex::word) && !reserved(word) {
                names.insert(word);
            }
        }
        names
    }

    /// The words of the declaration or proof around this offset, as far as
    /// there, or up to this place.
    pub fn words_up_to(&self, offset: usize, place: usize) -> impl Iterator<Item = &'a str> + '_ {
        let end = self
            .tokens
            .partition_point(|span| span.start < offset)
            .min(place);
        let start = (0..end).rev().find(|&at| self.begins(at)).unwrap_or(0);
        (start..end).map(|at| self.text(at))
    }

    // Whether what begins here is one side of an equation or of `is`. Then it is
    // no citation, though its function may have a `def spec` of its own name.
    fn is_fact(&self, name: usize) -> bool {
        let (mut at, mut open) = (name + 1, 0);
        loop {
            match self.text(at) {
                "(" => open += 1,
                ")" if open > 0 => open -= 1,
                ")" => (),
                "" => return false,
                word if open == 0 => return matches!(word, "=" | "is"),
                _ => (),
            }
            at += 1;
        }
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
                && self.cites_function(self.index + place)
            {
                let span = own[place].start..own[place + 1].end;
                cited.push((&self.source[span.clone()], span));
            } else if let Some(place) = place
                && (text(own[place]) != "refl" || self.statement_refl(self.index + place))
                && !self.is_fact(self.index + place)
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
        for at in self.items() {
            let name = self.proved(at + 1);
            match self.text(at) {
                "spec" => _ = declared.insert(name),
                "postulate" if name != "spec" => stands.push((name, None)),
                "postulate" => stands.push((self.text(at + 2), None)),
                "proof" => stands.push((name, Some((at + 2).min(self.tokens.len() - 1)))),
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
