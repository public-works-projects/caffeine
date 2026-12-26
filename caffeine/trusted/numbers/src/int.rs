//! A whole number that owns its words, for the proved arithmetic of `limbs`.
//! Only storage is new here: how much room a result gets, and cutting off
//! what `limbs` says is unused, so that it never works on padding. Printing divides by ten to the ninth.
use caffeine_limbs::{canonical, decimal, euclidean, signed};
use std::fmt;

/// Least word first. The highest word is not 0, and zero has no words and no
/// sign, so equal numbers are equal as data (Canonical.lean).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Int {
    negative: bool,
    words: Vec<u32>,
}

// `limbs` refuses only wrong room and division by zero.
const ROOM: &str = "the room fits the result";

impl From<i64> for Int {
    fn from(n: i64) -> Self {
        let size = n.unsigned_abs();
        let words = vec![size as u32, (size >> 32) as u32];
        let end = canonical::canonical(&words, n < 0);
        Self::cut(words, end)
    }
}

impl Int {
    fn cut(mut words: Vec<u32>, (negative, used): (bool, usize)) -> Self {
        words.truncate(used);
        Self { negative, words }
    }

    /// How many words these digits need at most: nine are less than one word.
    pub fn room(digits: &str) -> usize {
        digits.len().div_ceil(9)
    }

    /// Digits alone, without a sign.
    pub fn parse(digits: &str) -> Option<Self> {
        // Zeros in front would cost as much as other digits.
        let short = digits.trim_start_matches('0');
        let digits = if short.is_empty() {
            &digits[..digits.len().min(1)]
        } else {
            short
        };
        let mut words = vec![0; Self::room(digits)];
        let end = decimal::parse(&mut words, digits.as_bytes(), false)?;
        Some(Self::cut(words, end))
    }

    /// The number of words.
    pub fn length(&self) -> usize {
        self.words.len()
    }

    pub fn is_zero(&self) -> bool {
        self.words.is_empty()
    }

    pub fn is_negative(&self) -> bool {
        self.negative
    }

    pub fn is_positive(&self) -> bool {
        !self.negative && !self.is_zero()
    }

    /// One or minus one.
    pub fn is_unit(&self) -> bool {
        self.words == [1]
    }

    pub fn negated(&self) -> Self {
        Self {
            negative: !self.negative && !self.is_zero(),
            words: self.words.clone(),
        }
    }

    pub fn size(&self) -> Self {
        Self {
            negative: false,
            words: self.words.clone(),
        }
    }

    pub fn plus(&self, other: &Self) -> Self {
        let mut out = vec![0; self.length().max(other.length()) + 1];
        let (x, y) = (self, other);
        let end = signed::add(&mut out, &x.words, x.negative, &y.words, y.negative);
        Self::cut(out, end.expect(ROOM))
    }

    pub fn minus(&self, other: &Self) -> Self {
        let mut out = vec![0; self.length().max(other.length()) + 1];
        let (x, y) = (self, other);
        let end = signed::sub(&mut out, &x.words, x.negative, &y.words, y.negative);
        Self::cut(out, end.expect(ROOM))
    }

    pub fn times(&self, other: &Self) -> Self {
        let mut out = vec![0; self.length() + other.length()];
        let (x, y) = (self, other);
        let end = signed::mul(&mut out, &x.words, x.negative, &y.words, y.negative);
        Self::cut(out, end.expect(ROOM))
    }

    pub fn less(&self, other: &Self) -> bool {
        signed::less(&self.words, self.negative, &other.words, other.negative)
    }

    /// `self = q*by + r` with `0 <= r < |by|`. Nothing for `by = 0`.
    pub fn divided(&self, by: &Self) -> Option<(Self, Self)> {
        let (mut q, mut r) = (self.words.clone(), vec![0; by.length() + 1]);
        let (negative, used, rest) =
            euclidean::div_rem(&mut q, self.negative, &by.words, by.negative, &mut r)?;
        Some((Self::cut(q, (negative, used)), Self::cut(r, (false, rest))))
    }
}

impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (mut left, nine) = (self.size(), Self::from(1_000_000_000));
        let mut groups = vec![];
        while let Some((q, r)) = left.divided(&nine)
            && !left.is_zero()
        {
            groups.push(r.words.first().copied().unwrap_or(0));
            left = q;
        }
        let sign = if self.negative { "-" } else { "" };
        write!(f, "{sign}{}", groups.pop().unwrap_or(0))?;
        groups.iter().rev().try_for_each(|n| write!(f, "{n:09}"))
    }
}
