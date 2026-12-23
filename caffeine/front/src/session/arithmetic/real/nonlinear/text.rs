use super::{Equal, Row, Strict, Weak};
use crate::session::arithmetic::real_value::value;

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
            text.push_str(&value(coefficient, &row.denominator));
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
