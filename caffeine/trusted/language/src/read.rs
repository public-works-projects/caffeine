use crate::forms::Forms;
use crate::lex::{reserved, tokens};
use crate::syntax::{Atom, Formula, Line, Parameter, Spec, Term};
use crate::{Result, Span, fail};
use std::rc::Rc;

pub struct Reader<'a> {
    source: &'a str,
    // Where each line but the first starts.
    lines: Vec<usize>,
    tokens: Vec<Span>,
    index: usize,
    deepest: usize,
    // R-STEPS-32. Only declared heads take an implicit empty tuple.
    // Rank checking and rule admission remain independent of parsing.
    pub heads: std::collections::BTreeMap<&'a str, usize>,
    pub forms: Rc<Forms<'a>>,
    // The names that the headings around this place give, with their meaning.
    pub short: Vec<(&'a str, Term<'a>)>,
    /// Whether they are all the names there are.
    pub strict: bool,
    written_out: usize,
}

/// One form in a heading, as written.
pub struct Pattern<'a> {
    pub name: &'a str,
    pub args: Option<Vec<Self>>,
    pub span: Span,
}

impl std::fmt::Display for Pattern<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.write_str(self.name)?;
        let args: Vec<_> = self
            .args
            .iter()
            .flatten()
            .map(ToString::to_string)
            .collect();
        match args.is_empty() {
            true => Ok(()),
            false => write!(out, "({})", args.join(", ")),
        }
    }
}

// A short name can stand for a long term, and that for a longer one.
const MEANING: usize = 256;
const WRITTEN_OUT: usize = 262_144;

// The reserved words that only a declaration or a proof begins with.
fn begins(word: &str) -> bool {
    matches!(
        word,
        "sort" | "predicate" | "function" | "spec" | "postulate" | "proof"
    )
}

impl<'a> Reader<'a> {
    pub fn new(source: &'a str) -> Result<Self> {
        let ends = source.match_indices(['\n', '\r']);
        let ends = ends.filter(|(at, _)| !source[*at..].starts_with("\r\n"));
        Ok(Self {
            source,
            lines: ends.map(|(at, _)| at + 1).collect(),
            tokens: tokens(source, |_| {})?,
            index: 0,
            deepest: 0,
            heads: Default::default(),
            forms: Rc::default(),
            short: vec![],
            strict: false,
            written_out: 0,
        })
    }

    pub fn seek(&mut self, start: usize) {
        self.index = self.tokens.partition_point(|span| span.start < start);
    }

    pub fn current(&self) -> &'a str {
        &self.source[self.tokens[self.index].clone()]
    }

    pub fn here(&self) -> Span {
        self.tokens[self.index].clone()
    }

    pub fn through(&self, start: usize) -> Span {
        start..self.tokens[self.index - 1].end
    }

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

    /// Forget what a proof has left behind: the names that its headings give
    /// and the size of what they stand for.
    pub fn begin_proof(&mut self) {
        self.short.clear();
        self.deepest = 0;
        self.written_out = 0;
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

    pub fn eat(&mut self, text: &str) -> bool {
        if self.current() != text {
            return false;
        }
        self.index += 1;
        true
    }

    pub fn expect(&mut self, text: &str) -> Result<()> {
        if self.eat(text) {
            return Ok(());
        }
        fail("invalid", self.here(), format!("Expected `{text}`"))
    }

    pub fn name(&mut self) -> Result<&'a str> {
        let text = self.current();
        if reserved(text) {
            let message = format!("Expected a name. `{text}` is a reserved word");
            return fail("invalid", self.here(), message);
        }
        if !text.starts_with(|c: char| c.is_alphabetic() || c == '_') {
            return fail("invalid", self.here(), "Expected a name");
        }
        self.index += 1;
        Ok(text)
    }

    pub fn list<T>(&mut self, mut read: impl FnMut(&mut Self) -> Result<T>) -> Result<Vec<T>> {
        self.expect("(")?;
        let mut items = Vec::new();
        if !self.eat(")") {
            loop {
                items.push(read(self)?);
                if self.eat(")") {
                    break;
                }
                self.expect(",")?;
            }
        }
        Ok(items)
    }

    pub fn next(&self) -> &'a str {
        &self.source[self.tokens[self.index + 1].clone()]
    }

    pub fn empty_tuple(&self) -> bool {
        self.current() == "(" && &self.source[self.tokens[self.index + 1].clone()] == ")"
    }

    fn term(&mut self, depth: usize) -> Result<Term<'a>> {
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
            Some(self.list(|p| p.term(depth + 1))?)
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
            name,
            args,
            short: None,
        })
    }

    fn write_out(&mut self, meaning: &Term<'a>) -> Result<()> {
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
    pub fn side(&mut self) -> Result<Formula<'a>> {
        self.disjunction(0)
    }

    /// The number of a line, as people count them.
    pub fn line_of(&self, offset: usize) -> usize {
        1 + self.lines.partition_point(|&start| start <= offset)
    }

    /// `decreases` is an ordinary name if something is called so.
    pub fn decreases(&mut self) -> bool {
        !self.heads.contains_key("decreases") && self.eat("decreases")
    }

    pub fn number(&mut self) -> Option<u64> {
        let number = self.current().parse().ok()?;
        self.index += 1;
        Some(number)
    }

    /// One value, as after `match`.
    pub fn value(&mut self) -> Result<Term<'a>> {
        self.term(0)
    }

    pub fn pattern(&mut self, depth: usize) -> Result<Pattern<'a>> {
        let start = self.here().start;
        if depth >= 40 {
            return fail("unsupported", self.here(), "Term nesting limit exceeded");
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

    fn atom(&mut self) -> Result<Atom<'a>> {
        let start = self.here().start;
        let left = self.term(0)?;
        if self.current() == "!" && self.next() == "=" {
            self.index += 2;
            let right = self.term(0)?;
            let message = format!("Write `not {left} = {right}`");
            return fail("invalid", self.through(start), message);
        }
        if self.eat("=") {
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

    fn conjunction(&mut self, depth: usize) -> Result<Formula<'a>> {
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

    fn primary(&mut self, depth: usize) -> Result<Formula<'a>> {
        self.deepest = self.deepest.max(depth);
        if depth >= 40 {
            return fail("unsupported", self.here(), "Formula nesting limit exceeded");
        }
        if self.eat("not") {
            return Ok(Formula::Not(Box::new(self.primary(depth + 1)?)));
        }
        if self.eat("false") {
            return Ok(Formula::False);
        }
        if self.eat("(") {
            let part = self.formula(depth + 1)?;
            self.expect(")")?;
            return Ok(part);
        }
        if self.eat("iff") {
            self.expect("(")?;
            let left = self.formula(depth + 1)?;
            self.expect(",")?;
            let right = self.formula(depth + 1)?;
            self.expect(")")?;
            return Ok(Formula::Iff(Box::new(left), Box::new(right)));
        }
        Ok(Formula::Atomic(self.atom()?))
    }

    fn disjunction(&mut self, depth: usize) -> Result<Formula<'a>> {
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
        Ok(Formula::Or(parts))
    }

    // R-STEPS-17/21. Implication associates to the right, below "or".
    // Keep mixed or repeated infix equivalences explicitly grouped.
    pub fn formula(&mut self, depth: usize) -> Result<Formula<'a>> {
        let mut tail = self.disjunction(depth)?;
        if self.eat("iff") {
            let right = self.disjunction(depth)?;
            self.end_relation()?;
            return Ok(Formula::Iff(Box::new(tail), Box::new(right)));
        }
        let mut heads = Vec::new();
        while self.eat("implies") {
            let from = self.here().start;
            let next = self.next_operand(depth + heads.len(), from)?;
            heads.push(tail);
            tail = next;
        }
        self.end_relation()?;
        for head in heads.into_iter().rev() {
            tail = Formula::Implies(Box::new(head), Box::new(tail));
        }
        Ok(tail)
    }

    // Only another arrow tells us this operand is the head of a
    // grouped tail. Account for its surrounding group without reparsing.
    fn next_operand(&mut self, depth: usize, from: usize) -> Result<Formula<'a>> {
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

    // The first implication at minimum depth is the outermost one.
    // Strip only the parentheses enclosing the entire statement.
    fn sides(&self, first: usize, statement: &Formula, span: &Span) -> (Span, Span) {
        if !matches!(statement, Formula::Implies(..)) || statement.lem_pivot().is_some() {
            return (span.clone(), span.clone());
        }
        let tokens = &self.tokens[first..self.index];
        let mut depth = 0;
        let mut best = (usize::MAX, 0);
        for (i, t) in tokens.iter().enumerate() {
            match &self.source[t.clone()] {
                "(" => depth += 1,
                ")" => depth -= 1,
                "implies" if depth < best.0 => best = (depth, i),
                _ => {}
            }
        }
        let (outer, i) = best;
        (
            tokens[outer].start..tokens[i - 1].end,
            tokens[i + 1].start..tokens[tokens.len() - 1 - outer].end,
        )
    }

    pub fn parameter(&mut self) -> Result<Parameter<'a>> {
        let span = self.here();
        let name = self.name()?;
        self.expect(":")?;
        Ok(Parameter {
            name,
            sort: self.name()?,
            span,
        })
    }

    pub fn spec(&mut self, start: usize) -> Result<Spec<'a>> {
        self.expect("spec")?;
        let name = self.name()?;
        let params = if self.current() == "(" {
            self.list(Self::parameter)?
        } else {
            Vec::new()
        };
        self.expect("{")?;
        if self.current() == "show"
            || self
                .tokens
                .get(self.index + 1)
                .is_some_and(|next| &self.source[next.clone()] == ":")
        {
            return fail(
                "unsupported",
                self.here(),
                "Write one formula in a spec. Use `implies` for a premise.",
            );
        }
        let formula = self.here().start;
        let first = self.index;
        let statement = self.formula(0)?;
        if self.current() != "}" {
            return fail("unsupported", self.here(), "Caffeine expects one formula");
        }
        let statement_span = self.through(formula);
        let (head_span, conclusion_span) = self.sides(first, &statement, &statement_span);
        self.expect("}")?;
        Ok(Spec {
            name,
            params,
            statement,
            conclusion_span,
            head_span,
            statement_span,
            span: self.through(start),
        })
    }

    pub fn newline(&self) -> bool {
        self.source[self.tokens[self.index - 1].end..self.here().start].contains(['\n', '\r'])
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
    fn statement_refl(&self, at: usize) -> bool {
        let (word, next) = (&self.tokens[at], self.tokens.get(at + 1));
        let ranked = self.heads.get("refl").is_some_and(|&rank| rank > 0);
        let values = |next: &Span| {
            let between = &self.source[word.end..next.start];
            let apart = between.contains(['\n', '\r']) && !ranked;
            &self.source[next.clone()] == "(" && !apart
        };
        &self.source[word.clone()] == "refl" && next.is_some_and(values)
    }

    pub fn line(&mut self) -> Result<Line<'a>> {
        let line = match self.current() {
            "close" => {
                self.expect("close")?;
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
                    "Caffeine expects `assume F`, `F by rule(args)`, `F by G`, `t = t by refl` or `close`",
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

    pub fn place(&self) -> usize {
        self.index
    }

    /// Read on from this place. Gives its offset.
    pub fn go(&mut self, place: usize) -> usize {
        self.index = place;
        self.here().start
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

    pub fn end_line(&self) -> Result<()> {
        if !matches!(self.current(), "" | "}") && !self.newline() {
            return fail("invalid", self.here(), "Expected the end of a proof line");
        }
        Ok(())
    }
}

#[cfg(test)]
mod iff_tests;
#[cfg(test)]
mod negation_tests;
