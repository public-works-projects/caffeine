use super::{Candidate, Equal, Fact, Row, Strict, Weak};
use crate::session::arithmetic::polynomial::{Monomial, Polynomial};
use num_bigint::Sign;
use std::collections::BTreeSet;

const FACTORS: usize = 8;
const ATTEMPTS: usize = 64;
const ROWS: usize = 24;

pub(super) fn generate(target: &Row, facts: &[Fact]) -> Vec<Candidate> {
    let mut search = Search {
        target,
        attempts: 0,
        rows: Vec::new(),
    };
    if target.relation != Equal {
        search.squares();
        search.products(facts);
    }
    search.scales(facts);
    search.rows
}

struct Search<'a> {
    target: &'a Row,
    attempts: usize,
    rows: Vec<Candidate>,
}

impl Search<'_> {
    fn exhausted(&self) -> bool {
        self.attempts >= ATTEMPTS || self.rows.len() >= ROWS
    }

    fn offer(&mut self, left: &Row, right: &Row, rule: impl FnOnce() -> String) {
        self.attempts += 1;
        let denominator = &left.denominator * &right.denominator;
        if denominator.bits() > 384 {
            return;
        }
        let Some(poly) = left.poly.multiply(&right.poly) else {
            return;
        };
        if !poly
            .0
            .keys()
            .any(|term| !term.is_empty() && self.target.poly.0.contains_key(term))
        {
            return;
        }
        let relation = match (left.relation, right.relation) {
            (Equal, _) | (_, Equal) => Equal,
            (Strict, Strict) => Strict,
            _ => Weak,
        };
        if self.rows.iter().any(|c| {
            c.row.relation == relation && c.row.poly == poly && c.row.denominator == denominator
        }) {
            return;
        }
        let row = Row {
            poly,
            relation,
            denominator,
        };
        self.rows.push(Candidate { row, rule: rule() });
    }

    fn squares(&mut self) {
        self.binomial_squares();
        let halves = self
            .target
            .poly
            .0
            .iter()
            .filter_map(|(term, c)| (c.sign() == Sign::Plus).then(|| half(term)).flatten());
        for term in halves.take(FACTORS - self.attempts) {
            let text = term.join(" * ");
            let factor = monomial(term);
            self.offer(&factor, &factor, || format!("square ({text})"));
        }
    }

    fn binomial_squares(&mut self) {
        let polynomial = &self.target.poly.0;
        let positive_square = |atom: &String| {
            polynomial
                .get(&vec![atom.clone(), atom.clone()])
                .is_some_and(|c| c.sign() == Sign::Plus)
        };
        let factors = polynomial.iter().filter_map(|(term, coefficient)| {
            let [a, b] = term.as_slice() else { return None };
            (a != b && positive_square(a) && positive_square(b)).then_some((
                a,
                b,
                coefficient.sign(),
            ))
        });
        for (a, b, sign) in factors.take(4) {
            let (weight, operator) = if sign == Sign::Minus {
                (-1, "-")
            } else {
                (1, "+")
            };
            let mut factor = monomial(vec![a.clone()]);
            if factor
                .poly
                .add_term(vec![b.clone()], weight.into())
                .is_some()
            {
                self.offer(&factor, &factor, || format!("square ({a} {operator} {b})"));
            }
        }
    }

    fn products(&mut self, facts: &[Fact]) {
        let rows = visible(facts, |r| r.relation != Equal);
        for (i, a) in rows.iter().enumerate() {
            for b in &rows[i..] {
                if self.exhausted() {
                    return;
                }
                self.offer(&a.row, &b.row, || format!("product {} {}", a.name, b.name));
            }
        }
    }

    fn scales(&mut self, facts: &[Fact]) {
        let atoms: BTreeSet<_> = self
            .target
            .poly
            .0
            .keys()
            .filter(|m| m.len() > 1)
            .flatten()
            .collect();
        for equality in visible(facts, |r| r.relation == Equal) {
            for atom in atoms.iter().take(FACTORS) {
                if self.exhausted() {
                    return;
                }
                let factor = monomial(vec![(*atom).clone()]);
                self.offer(&equality.row, &factor, || {
                    format!("scale {} {atom}", equality.name)
                });
            }
        }
    }
}

fn half(term: &[String]) -> Option<Monomial> {
    let (pairs, rest) = term.as_chunks::<2>();
    (!pairs.is_empty() && rest.is_empty() && pairs.iter().all(|[a, b]| a == b))
        .then(|| pairs.iter().map(|[a, _]| a.clone()).collect())
}

fn monomial(term: Monomial) -> Row {
    Row {
        poly: Polynomial([(term, 1.into())].into()),
        denominator: 1.into(),
        relation: Weak,
    }
}

fn visible(facts: &[Fact], eligible: impl Fn(&Row) -> bool) -> Vec<&Fact> {
    facts
        .iter()
        .filter(|f| f.name != "@goal" && !f.row.poly.is_constant() && eligible(&f.row))
        .take(FACTORS)
        .collect()
}
