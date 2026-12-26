//! Whole numbers: `+`, `-`, `*`, `^` and comparisons.
use super::*;

const SIGNS: [&str; 8] = ["+", "-", "*", "^", "<=", ">=", "<", ">"];
const COMPARE: [&str; 6] = ["<=", ">=", "=", "<", ">", "!="];

// How tight a sign binds.
fn strength(name: &str, count: usize) -> usize {
    match (name, count) {
        ("+" | "-", 2) => 1,
        ("*", 2) => 2,
        ("-", 1) => 3,
        ("^", 2) => 4,
        _ => 5,
    }
}

pub(crate) fn is_sign(name: &str) -> bool {
    SIGNS.contains(&name)
}

/// Write a term with signs so that it reads back as the same term.
pub(crate) fn show<'a, N: Name<'a>>(
    name: &str,
    args: &[Term<'a, N>],
    out: &mut std::fmt::Formatter<'_>,
) -> std::fmt::Result {
    let own = strength(name, args.len());
    let side = |term: &Term<'a, N>, least: usize, out: &mut std::fmt::Formatter<'_>| {
        let inner = term.args.as_deref().unwrap_or_default();
        let bare = term.short.is_some() || strength(term.name.text(), inner.len()) >= least;
        match bare {
            true => write!(out, "{term}"),
            false => write!(out, "({term})"),
        }
    };
    match args {
        [left, right] if !matches!(name, "+" | "-" | "*" | "^") => {
            write!(out, "{left} {name} {right}")
        }
        [left, right] => {
            // `-a^2` is the opposite of a square, and `(-a)*b` needs no parentheses.
            side(left, own + usize::from(name == "^"), out)?;
            match own {
                1 => write!(out, " {name} ")?,
                _ => out.write_str(name)?,
            }
            side(right, own + 1, out)
        }
        [inner] => {
            out.write_str(name)?;
            side(inner, 4, out)
        }
        _ => out.write_str(name),
    }
}

/// Whether `Int` can mean the whole numbers: the file gives the name to
/// nothing of its own. A form of a data type stands in braces, a type not.
pub fn is_free(source: &str, tokens: &[Span]) -> bool {
    let text = |at: usize| tokens.get(at).map_or("", |span| &source[span.clone()]);
    let mut open = vec![];
    for at in 0..tokens.len() {
        let before = if at == 0 { "" } else { text(at - 1) };
        match text(at) {
            bracket @ ("(" | "{") => open.push(bracket),
            ")" | "}" => _ = open.pop(),
            crate::WHOLE => {
                let declared = matches!(
                    before,
                    "sort" | "data" | "def" | "function" | "predicate" | "spec"
                );
                let value = open.last() == Some(&"{") && !matches!(before, ":" | "->");
                if declared || value || text(at + 1) == ":" {
                    return false;
                }
            }
            _ => (),
        }
    }
    true
}

fn depth(term: &Term<Word>) -> usize {
    1 + term.args.iter().flatten().map(depth).max().unwrap_or(0)
}

impl<'a> Reader<'a> {
    /// Whether the file has whole numbers: `Int`, a numeral or a sign.
    pub fn has_numbers(&self) -> bool {
        let digit = |word: &str| word.starts_with(|c: char| c.is_ascii_digit());
        let mut words = self.tokens.iter().map(|span| &self.source[span.clone()]);
        self.whole && words.any(|word| word == crate::WHOLE || is_sign(word) || digit(word))
    }

    // A sign belongs to the term before it only on the same line, since a new
    // line may begin with `-` or `(`.
    fn sign(&self) -> Option<&'static str> {
        let known = self.whole && self.index > 0 && !self.newline();
        let word = self.current();
        SIGNS.into_iter().find(|sign| known && *sign == word)
    }

    // `<=` is two tokens. They must touch.
    pub(super) fn comparison(&mut self) -> Option<&'static str> {
        let one = self.current();
        let touch = self
            .tokens
            .get(self.index + 1)
            .is_some_and(|next| next.start == self.here().end);
        let two = match touch {
            true => format!("{one}{}", self.next()),
            false => String::new(),
        };
        let found = COMPARE.iter().find(|sign| **sign == two);
        let found = found.or_else(|| COMPARE.iter().find(|sign| **sign == one))?;
        self.index += found.len();
        Some(found)
    }

    pub(super) fn at_comparison(&mut self) -> bool {
        let place = self.index;
        let found = self.comparison().is_some();
        self.index = place;
        found
    }

    fn built(
        &self,
        sign: &'static str,
        args: Vec<Term<'a, Word<'a>>>,
        start: usize,
    ) -> Result<Term<'a, Word<'a>>> {
        let term = Term::call(sign.into(), args);
        if depth(&term) > 40 {
            let span = self.through(start);
            return fail("unsupported", span, "Term nesting limit exceeded");
        }
        Ok(term)
    }

    /// A term, with signs if the file may have whole numbers.
    pub(super) fn sum(&mut self, depth: usize) -> Result<Term<'a, Word<'a>>> {
        let start = self.here().start;
        let mut left = self.product(depth)?;
        while let Some(sign @ ("+" | "-")) = self.sign() {
            self.index += 1;
            let right = self.product(depth)?;
            left = self.built(sign, vec![left, right], start)?;
        }
        Ok(left)
    }

    fn product(&mut self, depth: usize) -> Result<Term<'a, Word<'a>>> {
        let start = self.here().start;
        let mut left = self.factor(depth)?;
        while self.sign() == Some("*") {
            self.index += 1;
            let right = self.factor(depth)?;
            left = self.built("*", vec![left, right], start)?;
        }
        Ok(left)
    }

    fn factor(&mut self, depth: usize) -> Result<Term<'a, Word<'a>>> {
        if depth >= 40 {
            return fail("unsupported", self.here(), "Term nesting limit exceeded");
        }
        let start = self.here().start;
        if self.whole && self.eat("-") {
            let inner = self.factor(depth + 1)?;
            return self.built("-", vec![inner], start);
        }
        let base = if self.whole && self.current() == "(" {
            self.index += 1;
            let inner = self.sum(depth + 1)?;
            self.expect(")")?;
            inner
        } else if self.whole && self.current().starts_with(|c: char| c.is_ascii_digit()) {
            self.numeral()?
        } else {
            self.term(depth)?
        };
        if self.sign() != Some("^") {
            return Ok(base);
        }
        self.index += 1;
        let power = self.numeral()?;
        let raised = self.built("^", vec![base, power], start)?;
        if self.sign() == Some("^") {
            let message = "Write parentheses, as in `(a^2)^3`";
            return fail("invalid", self.here(), message);
        }
        Ok(raised)
    }

    pub(super) fn numeral(&mut self) -> Result<Term<'a, Word<'a>>> {
        let text = self.current();
        let plain = text.bytes().all(|b| b.is_ascii_digit()) && !text.is_empty();
        if !plain || text.len() > 1 && text.starts_with('0') {
            return fail("invalid", self.here(), "Expected a whole number, like `12`");
        }
        self.index += 1;
        Ok(Term::call(text.into(), vec![]))
    }

    // Whether the `(` here begins a term, as in `(a + b)*c = d`, and not a
    // formula. Then a sign follows its `)` on the same line.
    pub(super) fn at_grouped_term(&mut self) -> bool {
        if !self.whole || self.current() != "(" {
            return false;
        }
        let place = self.index;
        let mut open = 0;
        while !self.current().is_empty() {
            match self.current() {
                "(" => open += 1,
                ")" => open -= 1,
                _ => (),
            }
            self.index += 1;
            if open == 0 {
                break;
            }
        }
        let after = self.sign().is_some() || !self.newline() && self.at_comparison();
        self.index = place;
        after
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(source: &str) -> String {
        match Reader::new(source).and_then(|mut p| p.formula(0)) {
            Ok(formula) => formula.to_string(),
            Err(error) => error.message,
        }
    }

    #[test]
    fn signs_read_back() {
        for text in [
            "a - (b - c) = a - b + c",
            "a*(b + c)*d <= -(a + b)^2",
            "(-a)^2 = a*a and -a^2 < 0",
            "-a*b = -(a*b)",
            "(a + b)*c >= 3 or not (a = b and b > -2)",
            "a*(b*c) - -3 = f(a + 1, (a + 1)^2)",
        ] {
            assert_eq!(read(text), text);
        }
        assert_eq!(read("((a)) = (1)"), "a = 1");
        assert_eq!(read("(a <= b)"), "a <= b");
    }

    #[test]
    fn what_is_no_number_is_refused() {
        for (text, message) in [
            ("a = 01", "Expected a whole number, like `12`"),
            ("a = 1x", "Expected a whole number, like `12`"),
            ("a^b = 1", "Expected a whole number, like `12`"),
        ] {
            assert_eq!(read(text), message);
        }
    }
}
