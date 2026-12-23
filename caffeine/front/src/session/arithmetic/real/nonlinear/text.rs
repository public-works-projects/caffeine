use super::{Equal, Row, Strict, Weak};
use crate::session::arithmetic::polynomial::gcd;
use num_bigint::BigInt;

const MAX_TEXT: usize = 2048;

pub(super) fn row(row: &Row) -> Option<String> {
    let relation = match row.relation {
        Equal => "=",
        Strict => ">",
        Weak => ">=",
    };
    let mut text = String::new();
    for (term, coefficient) in &row.poly.0 {
        if !text.is_empty() {
            text.push_str(" + ");
        }
        if term.is_empty() || coefficient != &row.denominator {
            let (n, d) = reduced(coefficient, &row.denominator);
            text.push_str(&if d == 1.into() {
                format!("{n}.0")
            } else {
                format!("{n}/{d}")
            });
            if !term.is_empty() {
                text.push_str(" * ");
            }
        }
        text.push_str(&term.join(" * "));
        if text.len() > MAX_TEXT {
            return None;
        }
    }
    (!text.is_empty()).then(|| format!("{text} {relation} 0.0"))
}

pub(super) fn weight(n: &BigInt, d: &BigInt) -> String {
    let (n, d) = reduced(n, d);
    if d == 1.into() {
        n.to_string()
    } else {
        format!("{n}/{d}")
    }
}

fn reduced(n: &BigInt, d: &BigInt) -> (BigInt, BigInt) {
    let common = gcd(n.clone(), d.clone());
    (n / &common, d / common)
}
