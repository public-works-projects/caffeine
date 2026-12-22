// Bounded exact search-side arithmetic. The kernel redoes every calculation.
use num_bigint::{BigInt, Sign};
use std::collections::BTreeMap;

const TERMS: usize = 48;
const DEGREE: usize = 4;
const BITS: u64 = 384;

pub(super) type Monomial = Vec<String>;

#[derive(Clone, Debug, PartialEq, Eq, Default, PartialOrd, Ord)]
pub(super) struct Polynomial(pub(super) BTreeMap<Monomial, BigInt>);

impl Polynomial {
    pub(super) fn constant(value: BigInt) -> Option<Self> {
        let mut polynomial = Self::default();
        polynomial.add_term(Vec::new(), value)?;
        Some(polynomial)
    }

    pub(super) fn atom(name: String) -> Self {
        Self(BTreeMap::from([(vec![name], 1.into())]))
    }

    pub(super) fn add_term(&mut self, term: Monomial, value: BigInt) -> Option<()> {
        if value.bits() > BITS || term.len() > DEGREE {
            return None;
        }
        let total = self.0.entry(term.clone()).or_default();
        *total += value;
        if total.sign() == Sign::NoSign {
            self.0.remove(&term);
        } else if total.bits() > BITS || self.0.len() > TERMS {
            return None;
        }
        Some(())
    }

    pub(super) fn add_scaled(&mut self, other: &Self, factor: &BigInt) -> Option<()> {
        for (term, coefficient) in &other.0 {
            self.add_term(term.clone(), coefficient * factor)?;
        }
        Some(())
    }

    pub(super) fn scale(&self, factor: &BigInt) -> Option<Self> {
        let mut result = Self::default();
        result.add_scaled(self, factor)?;
        Some(result)
    }

    pub(super) fn multiply(&self, other: &Self) -> Option<Self> {
        if self.0.len() * other.0.len() > 192 {
            return None;
        }
        let mut result = Self::default();
        for (left, a) in &self.0 {
            for (right, b) in &other.0 {
                let mut product: Monomial = left.iter().chain(right).cloned().collect();
                product.sort();
                result.add_term(product, a * b)?;
            }
        }
        Some(result)
    }

    pub(super) fn offset(&self) -> BigInt {
        self.0.get(&Vec::new()).cloned().unwrap_or_default()
    }

    pub(super) fn is_constant(&self) -> bool {
        self.0.keys().all(Vec::is_empty)
    }

    pub(super) fn display(&self, equality: bool) -> String {
        let mut lhs = self
            .0
            .iter()
            .filter(|(term, _)| !term.is_empty())
            .map(|(term, c)| {
                let factors = term.join(" * ");
                if *c == BigInt::from(1) {
                    factors
                } else {
                    format!("{c} * {factors}")
                }
            })
            .collect::<Vec<_>>();
        if lhs.is_empty() {
            lhs.push("0".into());
        }
        let op = if equality { "=" } else { ">=" };
        format!("{} {op} {}", lhs.join(" + "), -self.offset())
    }

    pub(super) fn round(&self) -> Option<(Self, BigInt)> {
        let divisor = self
            .0
            .iter()
            .filter(|(term, _)| !term.is_empty())
            .fold(BigInt::default(), |d, (_, c)| gcd(d, c.clone()));
        if divisor <= 1.into() {
            return None;
        }
        let mut result = Self::default();
        for (term, c) in &self.0 {
            let mut divided = c / &divisor;
            // The constant in a weak row is the negative of the lower bound.
            // Floor it so the bound uses the ceiling, including negative bounds.
            if term.is_empty() && (c % &divisor).sign() == Sign::Minus {
                divided -= 1;
            }
            result.add_term(term.clone(), divided)?;
        }
        Some((result, divisor))
    }
}

pub(super) fn number(s: &str) -> Option<BigInt> {
    let digits = s.strip_prefix('-').unwrap_or(s);
    if digits.is_empty() || digits.len() > 116 || !digits.bytes().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let n: BigInt = s.parse().ok()?;
    (n.bits() <= BITS).then_some(n)
}

pub(super) fn gcd(mut a: BigInt, mut b: BigInt) -> BigInt {
    while b.sign() != Sign::NoSign {
        let rem = a % &b;
        a = b;
        b = rem;
    }
    if a.sign() == Sign::Minus { -a } else { a }
}
