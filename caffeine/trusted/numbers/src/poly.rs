//! A term multiplied out: whole numbers times products of atoms. An atom is
//! any term that is not `+`, `-`, `*`, `^` or a numeral, compared as written.
use crate::int::Int;
use crate::{Exhausted, Work};
use caffeine_language::syntax::Term;
use caffeine_ordered::Map;
use std::collections::BTreeMap;

/// Atoms with how often each is taken, in order.
pub type Product = Vec<(u32, u32)>;

#[derive(Clone, Default, Debug, Eq, PartialEq)]
pub struct Poly(BTreeMap<Product, Int>);

// More words than this no coefficient may have.
const WORDS: usize = 2048;

// More different atoms than this no product may have.
const FACTORS: usize = 64;

/// How long a number is, for what working with it costs.
pub fn size(n: &Int) -> usize {
    1 + n.length()
}

impl Poly {
    pub fn number(n: impl Into<Int>) -> Self {
        let n = n.into();
        let kept = (!n.is_zero()).then_some((vec![], n));
        Self(kept.into_iter().collect())
    }

    /// One product of atoms.
    pub fn single(product: Product) -> Self {
        Self([(product, Int::from(1))].into())
    }

    pub fn parts(&self) -> impl Iterator<Item = (&Product, &Int)> {
        self.0.iter()
    }

    /// The part without atoms.
    pub fn constant(&self) -> Int {
        self.0.get(&vec![]).cloned().unwrap_or_default()
    }

    /// This number, if nothing else is there.
    pub fn as_number(&self) -> Option<Int> {
        let plain = self.0.keys().all(Vec::is_empty);
        plain.then(|| self.constant())
    }

    /// This and `times` times the other.
    pub fn plus(&self, times: &Int, other: &Self, work: &mut Work) -> Result<Self, Exhausted> {
        let mut sum = self.0.clone();
        for (product, n) in &other.0 {
            work.spend(size(times).saturating_mul(size(n)))?;
            let entry = sum.entry(product.clone()).or_default();
            *entry = entry.plus(&times.times(n));
            if entry.length() > WORDS {
                return Err(Exhausted);
            }
        }
        work.spend(1 + sum.len())?;
        sum.retain(|_, n| !n.is_zero());
        Ok(Self(sum))
    }

    pub fn minus(&self, other: &Self, work: &mut Work) -> Result<Self, Exhausted> {
        self.plus(&Int::from(-1), other, work)
    }

    pub fn negated(&self) -> Self {
        Self(
            self.0
                .iter()
                .map(|(p, n)| (p.clone(), n.negated()))
                .collect(),
        )
    }

    pub fn times(&self, other: &Self, work: &mut Work) -> Result<Self, Exhausted> {
        let mut all = BTreeMap::new();
        for (left, m) in &self.0 {
            for (right, n) in &other.0 {
                let units = size(m).saturating_mul(size(n));
                work.spend(units.saturating_add(left.len() + right.len()))?;
                let sum: &mut Int = all.entry(join(left, right)?).or_default();
                *sum = sum.plus(&m.times(n));
                if sum.length() > WORDS {
                    return Err(Exhausted);
                }
            }
        }
        all.retain(|_, n| !n.is_zero());
        Ok(Self(all))
    }
}

fn join(left: &Product, right: &Product) -> Result<Product, Exhausted> {
    let mut all = Map::<u32, FACTORS>::new(0);
    for &(atom, times) in left.iter().chain(right) {
        let sum = all.get(atom).unwrap_or(0).checked_add(times);
        if !all.insert(atom, sum.ok_or(Exhausted)?) {
            return Err(Exhausted);
        }
    }
    Ok(all.as_slice().to_vec())
}

/// The atoms seen so far.
#[derive(Default)]
pub struct Atoms<'a>(BTreeMap<Term<'a>, u32>);

impl<'a> Atoms<'a> {
    pub fn poly(&mut self, term: &Term<'a>, work: &mut Work) -> Result<Poly, Exhausted> {
        work.spend(1 + reading(term.name.text()))?;
        let args = term.args.as_deref().unwrap_or_default();
        match (term.name.text(), args) {
            ("+", [left, right]) => {
                let (left, right) = (self.poly(left, work)?, self.poly(right, work)?);
                left.plus(&Int::from(1), &right, work)
            }
            ("-", [left, right]) => {
                let (left, right) = (self.poly(left, work)?, self.poly(right, work)?);
                left.minus(&right, work)
            }
            ("-", [inner]) => Ok(self.poly(inner, work)?.negated()),
            ("*", [left, right]) => {
                let (left, right) = (self.poly(left, work)?, self.poly(right, work)?);
                left.times(&right, work)
            }
            ("^", [base, power]) => {
                let power = is_numeral(power)
                    .then(|| power.name.text().parse::<u32>().ok())
                    .flatten();
                let base = self.poly(base, work)?;
                let mut all = Poly::number(1);
                // Each round costs at least one unit.
                for _ in 0..power.ok_or(Exhausted)? {
                    work.spend(1)?;
                    all = all.times(&base, work)?;
                }
                Ok(all)
            }
            _ => Ok(
                match is_numeral(term)
                    .then(|| Int::parse(term.name.text()))
                    .flatten()
                {
                    Some(n) => Poly::number(n),
                    None => {
                        let atom = self.atom(term, work)?;
                        Poly([(vec![(atom, 1)], Int::from(1))].into())
                    }
                },
            ),
        }
    }

    // `fib(2 - 1)` and `fib(1)` are one atom: what only written numbers stand
    // in is calculated. With a name in it, as in `f(n + n)`, it is not.
    fn atom(&mut self, term: &Term<'a>, work: &mut Work) -> Result<u32, Exhausted> {
        if let Some(&atom) = self.0.get(term) {
            return Ok(atom);
        }
        let mut atom = 0;
        for (known, &number) in &self.0 {
            if same(known, term, work)? {
                atom = number;
                break;
            }
            atom = atom.max(number.checked_add(1).ok_or(Exhausted)?);
        }
        // Then both spellings have the number.
        self.0.insert(term.clone(), atom);
        Ok(atom)
    }

    pub fn names(&self) -> Vec<&Term<'a>> {
        let mut names: Vec<_> = self.0.iter().collect();
        names.sort_by_key(|named| named.1);
        names.dedup_by_key(|named| *named.1);
        names.into_iter().map(|named| named.0).collect()
    }
}

// The same term, if each part with only written numbers counts as its value.
fn same(one: &Term, other: &Term, work: &mut Work) -> Result<bool, Exhausted> {
    work.spend(1)?;
    if is_written(one) && is_written(other) {
        return Ok(value(one, work)? == value(other, work)?);
    }
    let (Some(left), Some(right)) = (&one.args, &other.args) else {
        return Ok(one == other);
    };
    if one.name != other.name || left.len() != right.len() {
        return Ok(false);
    }
    for (left, right) in left.iter().zip(right) {
        if !same(left, right, work)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether only written numbers and signs stand in it.
pub fn is_written(term: &Term) -> bool {
    let sign = matches!(term.name.text(), "+" | "-" | "*" | "^");
    let args = term.args.as_deref().unwrap_or_default();
    is_numeral(term) || sign && !args.is_empty() && args.iter().all(is_written)
}

/// The value of such a term.
pub fn value(term: &Term, work: &mut Work) -> Result<Option<Int>, Exhausted> {
    if !is_written(term) {
        return Ok(None);
    }
    Ok(Atoms::default().poly(term, work)?.as_number())
}

// Each digit goes through all words of the result, see `limbs::decimal`.
fn reading(digits: &str) -> usize {
    digits.len() * Int::room(digits) / 16
}

/// A numeral has no inputs and only digits.
pub fn is_numeral(term: &Term) -> bool {
    let digits =
        !term.name.text().is_empty() && term.name.text().bytes().all(|b| b.is_ascii_digit());
    let bare = term.args.as_ref().is_some_and(Vec::is_empty);
    digits && bare
}
