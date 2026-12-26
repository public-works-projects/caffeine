//! Lines about whole numbers. The crate `numbers` shows that the named facts
//! give the claim. That is one more rule, `facts implies claim`, true
//! everywhere. The judge then forces its facts and its claim like those of
//! any other rule, so a fact that is not known here is never used.
use super::judge::LINE;
use super::select::Citation;
use super::*;
use caffeine_language::syntax::Counting;
use caffeine_numbers::int::Int;
use caffeine_numbers::plan::{How, Planner, Trouble};
use caffeine_numbers::poly::{Atoms, is_numeral, is_written, value};
use caffeine_numbers::truth::{Question, Refused, Truth, prove, questions};
use caffeine_numbers::{Work, follows, tell};

const LIMIT: &str = "Too much to calculate for one line. State an intermediate result.";
// What a message may cost.
const TELLING: usize = 200_000;
// How many written numbers of a line are told apart, each from each.
const APART: usize = 16;

impl<'a> Proof<'a> {
    pub(super) fn count(
        &mut self,
        book: &Book<'a>,
        claim: Formula<'a>,
        counting: &Counting<'a>,
        span: &Span,
    ) -> Result<()> {
        let locals = &book.specs[self.name].params;
        for fact in &counting.facts {
            book.signature.formula(fact, locals, span)?;
        }
        if let Some(by) = &counting.by {
            let whole = Some(caffeine_language::WHOLE);
            book.signature.check(by, locals, whole, span)?;
        }
        let how = match (counting.word, &counting.by) {
            ("multiplying", by) => How::Multiply(by.clone()),
            ("dividing", Some(by)) => How::Divide(by.clone()),
            ("squaring", Some(by)) => How::Square(by.clone()),
            // A fact by itself is a fact times itself.
            ("squaring", None) => How::Multiply(None),
            _ => How::Add,
        };
        let label = counting.to_string();
        match self.calculated(book, &claim, (&how, &counting.facts), span)? {
            Ok(rule) => self.select(claim, rule, None, Citation::Numbers(label), span),
            Err(why) => {
                let message = match counting.word {
                    "numbers" => format!("Calculating alone does not give {claim}. {why}"),
                    _ => format!("{label} does not give {claim}. {why}"),
                };
                fail("open", span.clone(), message.trim_end())
            }
        }
    }

    /// `F by A and B`, where the judge knows no way from A and B to F.
    pub(super) fn add_up(
        &mut self,
        book: &Book<'a>,
        claim: Formula<'a>,
        reason: &Formula<'a>,
        refused: caffeine_language::Diagnostic,
        span: &Span,
    ) -> Result<()> {
        let facts: Vec<_> = reason.parts().into_iter().cloned().collect();
        let numeric = |formula: &Formula<'a>| {
            let mut terms = vec![];
            formula.terms(&mut terms);
            let params = &book.specs[self.name].params;
            terms.iter().any(|term| whole(book, params, term)) || *formula == Formula::False
        };
        if refused.status != "open" || !numeric(&claim) || !facts.iter().all(numeric) {
            return Err(refused);
        }
        match self.calculated(book, &claim, (&How::Add, &facts), span)? {
            Ok(rule) => {
                let label = Citation::Numbers(reason.to_string());
                self.select(claim, rule, None, label, span)
            }
            // Nothing more is known about it than that the judge refused.
            Err(why) if why.is_empty() => Err(refused),
            Err(why) => fail(
                "open",
                span.clone(),
                format!("{reason} does not give {claim}. {why}"),
            ),
        }
    }

    /// What is cited, without the conditions that are true everywhere because
    /// they compare written numbers, or a term with itself: nobody has to write
    /// `2 >= 1 by numbers`, or `n <= n`. So the rest says the same.
    pub(super) fn sure(
        &mut self,
        book: &Book<'a>,
        says: Formula<'a>,
        span: &Span,
    ) -> Result<Formula<'a>> {
        if !book.signature.numbers {
            return Ok(says);
        }
        Ok(match says {
            Formula::And(parts) => {
                let parts = parts.into_iter().map(|part| self.sure(book, part, span));
                Formula::And(parts.collect::<Result<_>>()?)
            }
            Formula::Implies(head, tail) => {
                let tail = self.sure(book, *tail, span)?;
                let (mut left, count) = (vec![], head.parts().len());
                for part in head.parts() {
                    if !(written(part) && self.is_true(book, part, span)?) {
                        left.push(part.clone());
                    }
                }
                let head = match left.len() == count {
                    true => Some(*head),
                    false => caffeine_language::read::all(left),
                };
                match head {
                    Some(head) => Formula::Implies(Box::new(head), Box::new(tail)),
                    None => tail,
                }
            }
            says => says,
        })
    }

    /// `select`, where a refused line is asked once more with what the written
    /// numbers in it and in its reason come to: `fib(2 - 1)` is `fib(1)`.
    /// That is said by `2 - 1 = 1` and `not 1 = 2`, which are true everywhere.
    pub(super) fn compared(
        &mut self,
        book: &Book<'a>,
        (claim, reason): (Formula<'a>, Formula<'a>),
        says: Option<Formula<'a>>,
        citation: Citation<'a>,
        span: &Span,
    ) -> Result<()> {
        if !book.signature.numbers {
            return self.select(claim, reason, says, citation, span);
        }
        let again = (
            claim.clone(),
            reason.clone(),
            says.clone(),
            citation.clone(),
        );
        let Err(refused) = self.select(claim, reason, says, citation, span) else {
            return Ok(());
        };
        let (claim, reason, says, citation) = again;
        if refused.status != "open" {
            return Err(refused);
        }
        let all = [Some(&claim), Some(&reason), says.as_ref()];
        let mut equal = self.values(book, all.into_iter().flatten(), span)?;
        if equal.is_empty() {
            return Err(refused);
        }
        let local = matches!(citation, Citation::Local);
        let (reason, says) = match says {
            None if !local => {
                equal.insert(0, reason);
                (Formula::And(equal), None)
            }
            says => {
                equal.splice(0..0, says);
                (reason, Some(Formula::And(equal)))
            }
        };
        let found = self.select(claim, reason, says, citation, span);
        found.map_err(|_| refused)
    }

    // Which of the written numbers in these are the same, `2 - 1 = 1`, and
    // which are not, `not 1 = 2`.
    fn values<'f>(
        &mut self,
        book: &Book<'a>,
        all: impl Iterator<Item = &'f Formula<'a>>,
        span: &Span,
    ) -> Result<Vec<Formula<'a>>>
    where
        'a: 'f,
    {
        let mut terms = BTreeSet::new();
        for formula in all {
            let (long, mut found) = (formula.long(&|_| false), vec![]);
            long.terms(&mut found);
            terms.extend(found.into_iter().filter(|term| is_written(term)).cloned());
        }
        let mut work = Work(LINE.min(self.work));
        let before = work.0;
        let mut known: Vec<(Int, Term)> = vec![];
        let mut said = vec![];
        // The numerals come first, so that each is compared with one of them.
        let (plain, longer): (Vec<_>, Vec<_>) = terms.into_iter().partition(is_numeral);
        for term in plain.into_iter().chain(longer) {
            let Ok(Some(own)) = value(&term, &mut work) else {
                break;
            };
            if work.spend(known.len()).is_err() {
                break;
            }
            match known.iter().find(|other| other.0 == own) {
                Some((_, same)) => said.push(Formula::Atomic(Atom::Equal(term, same.clone()))),
                None => known.push((own, term)),
            }
        }
        for (at, (_, one)) in known.iter().enumerate().take(APART) {
            for (_, other) in &known[..at] {
                let equal = Atom::Equal(other.clone(), one.clone());
                said.push(Formula::Not(Box::new(Formula::Atomic(equal))));
            }
        }
        self.charge(before - work.0, span)?;
        let mut sure = vec![];
        for one in said {
            if self.is_true(book, &one, span)? {
                sure.push(one);
            }
        }
        Ok(sure)
    }

    fn is_true(&mut self, book: &Book<'a>, part: &Formula<'a>, span: &Span) -> Result<bool> {
        let mut work = Work(LINE.min(self.work));
        let before = work.0;
        let params = &book.specs[self.name].params;
        let whole = |term: &Term<'a>| whole(book, params, term);
        let found = follows(std::iter::empty(), part, &whole, &mut work);
        self.charge(before - work.0, span)?;
        Ok(found.unwrap_or(false))
    }

    // The rule, or why there is none.
    fn calculated(
        &mut self,
        book: &Book<'a>,
        claim: &Formula<'a>,
        (how, facts): (&How<'a>, &[Formula<'a>]),
        span: &Span,
    ) -> Result<std::result::Result<Formula<'a>, String>> {
        let mut work = Work(LINE.min(self.work));
        let before = work.0;
        let params = &book.specs[self.name].params;
        let whole = |term: &Term<'a>| whole(book, params, term);
        let mut planner = Planner {
            how,
            facts,
            claim,
            atoms: Atoms::default(),
            trouble: Trouble::default(),
        };
        let mut atoms = Atoms::default();
        let found = {
            let find = |question: &Question, atoms: &mut Atoms<'a>, work: &mut Work| {
                planner.find(question, atoms, work)
            };
            prove(facts, claim, &whole, &mut atoms, &mut work, find)
        };
        let trouble = std::mem::take(&mut planner.trouble);
        self.charge(before - work.0, span)?;
        let refused = match found.map(Truth::formula) {
            Ok(rule) => return Ok(Ok(rule)),
            Err(refused) => refused,
        };
        Ok(Err(match refused {
            Refused::Limit => return fail("unsupported", span.clone(), LIMIT),
            Refused::Foreign => {
                "Only comparisons of whole numbers can be calculated with".to_owned()
            }
            Refused::Part(part) => {
                // The message is paid for as well, since a file may have many.
                self.charge(TELLING, span)?;
                let unnamed = self.would_help(book, (how, facts, claim), span)?;
                let mut work = Work(TELLING);
                let all = questions(facts, claim, &whole, &mut atoms, &mut work);
                let question = all
                    .ok()
                    .and_then(|mut all| (part < all.len()).then(|| all.swap_remove(part)));
                question.map_or_else(String::new, |question| {
                    let line = (how, facts, claim);
                    tell::why(
                        line,
                        &question,
                        &trouble,
                        &unnamed,
                        (&mut atoms, &whole),
                        &mut work,
                    )
                })
            }
        }))
    }

    // Facts that are known here and would make the refused line right: one if
    // one is enough, else as few as are left when each is tried without.
    // Only for the message.
    fn would_help(
        &mut self,
        book: &Book<'a>,
        (how, facts, claim): (&How<'a>, &[Formula<'a>], &Formula<'a>),
        span: &Span,
    ) -> Result<Vec<Formula<'a>>> {
        let mut more = self.unnamed(facts, span)?;
        more.truncate(24);
        let params = &book.specs[self.name].params;
        let whole = |term: &Term<'a>| whole(book, params, term);
        let mut work = Work(TELLING);
        let mut enough = |more: &[Formula<'a>]| {
            let all: Vec<_> = facts.iter().chain(more).cloned().collect();
            let mut planner = Planner {
                how,
                facts: &all,
                claim,
                atoms: Atoms::default(),
                trouble: Trouble::default(),
            };
            let find = |question: &Question, atoms: &mut Atoms<'a>, work: &mut Work| {
                planner.find(question, atoms, work)
            };
            prove(&all, claim, &whole, &mut Atoms::default(), &mut work, find).is_ok()
        };
        if let Some(one) = more.iter().find(|one| enough(std::slice::from_ref(*one))) {
            return Ok(vec![one.clone()]);
        }
        if !enough(&more) {
            return Ok(vec![]);
        }
        for at in (0..more.len()).rev() {
            let one = more.remove(at);
            if !enough(&more) {
                more.insert(at, one);
            }
        }
        Ok(more)
    }

    /// The comparisons of numbers that are known at this place.
    pub(super) fn comparisons(&mut self, leaf: usize, span: &Span) -> Result<Vec<Formula<'a>>> {
        let ids = self.visible_ids(leaf, span)?;
        let facts = ids
            .into_iter()
            .flat_map(|id| self.facts[id].formula.parts());
        Ok(facts.filter(|part| compares(part)).cloned().collect())
    }

    // The comparisons of numbers that are known here and not named.
    fn unnamed(&mut self, facts: &[Formula<'a>], span: &Span) -> Result<Vec<Formula<'a>>> {
        let mut found: Vec<Formula<'a>> = vec![];
        for leaf in self.leaves() {
            for part in self.comparisons(leaf, span)? {
                if !facts.contains(&part) && !found.contains(&part) {
                    found.push(part);
                }
            }
        }
        Ok(found)
    }
}

fn whole<'a>(book: &Book<'a>, params: &[Parameter<'a>], term: &Term<'a>) -> bool {
    book.signature.numbers && book.signature.kind(term, params) == Some(caffeine_language::WHOLE)
}

// A comparison without any name in it, or of a term with itself.
fn written(formula: &Formula) -> bool {
    match formula {
        Formula::Not(inner) => written(inner),
        Formula::Atomic(Atom::Predicate(term)) => match term.args.as_deref() {
            Some([left, right]) if term.compares() => {
                left == right || is_written(left) && is_written(right)
            }
            _ => false,
        },
        Formula::Atomic(Atom::Equal(left, right)) => {
            left == right || is_written(left) && is_written(right)
        }
        _ => false,
    }
}

fn compares(formula: &Formula) -> bool {
    match formula {
        Formula::Not(inner) => compares(inner),
        Formula::Atomic(Atom::Predicate(term)) => term.compares(),
        Formula::Atomic(Atom::Equal(..)) => true,
        _ => false,
    }
}
