//! The reasons that say what is done with whole numbers.
use super::*;
use crate::syntax::Counting;

/// PROVISIONAL (ren, N1): the words for what is done with facts. `numbers` is
/// decided (N11).
const OPERATIONS: [&str; 3] = ["multiplying", "dividing", "squaring"];

// The first written number that something is taken times.
fn factor<'a>(fact: &Formula<'a, Word<'a>>) -> Option<&'a str> {
    let mut terms = vec![];
    fact.terms(&mut terms);
    let products = terms.iter().filter(|term| term.name.text() == "*");
    let mut factors = products.flat_map(|term| term.args.iter().flatten());
    let number = |term: &&Term<Word>| term.name.text().starts_with(|c: char| c.is_ascii_digit());
    factors.find(number).map(|term| term.name.text())
}
impl<'a> Reader<'a> {
    /// `numbers`, or a word for what is done with the facts after it.
    pub(super) fn counting(&mut self) -> Result<Option<Counting<'a>>> {
        let word = self.current();
        if !self.whole || self.heads.contains_key(word) {
            return Ok(None);
        }
        if word == "numbers" {
            self.index += 1;
            return Ok(Some(Counting {
                word: "numbers",
                facts: vec![],
                by: None,
            }));
        }
        let Some(word) = OPERATIONS.into_iter().find(|known| *known == word) else {
            return Ok(None);
        };
        self.index += 1;
        let start = self.here().start;
        let named = self.formula(0)?;
        // `squaring n` takes a term.
        if word == "squaring"
            && let Formula::Atomic(Atom::Predicate(term)) = &named
            && !term.compares()
        {
            return Ok(Some(Counting {
                word,
                facts: vec![],
                by: Some(term.clone()),
            }));
        }
        let facts: Vec<_> = named.parts().into_iter().cloned().collect();
        let by = match word != "squaring" && self.eat("by") {
            true => Some(self.sum(0)?),
            false => None,
        };
        let message = match (word, &by, facts.len()) {
            ("dividing", None, _) => {
                let by = factor(&named).unwrap_or("t");
                format!("Say by what, for example `dividing {named} by {by}`")
            }
            ("multiplying", None, 1) => format!(
                "Say by what: `multiplying {named} by t`, or name two facts: \
                 `multiplying {named} and ..`"
            ),
            _ => return Ok(Some(Counting { word, facts, by })),
        };
        fail("invalid", self.through(start), message)
    }
}
