//! Render generated TERM-NUM targets as source. The trusted matching rule
//! always uses the typed tree, including when the user edits this spelling.
use super::{Kind, Term, int_operator};
use std::fmt::Write;

impl Term {
    pub(crate) fn decrease_text(&self) -> String {
        let mut out = String::new();
        write(self, 0, &mut out);
        out
    }
}

fn write(term: &Term, minimum: u8, out: &mut String) {
    let Some((op, left, right)) = binary(term) else {
        write!(out, "{term}").expect("write to string");
        return;
    };
    let power = match op {
        "or" => 1,
        "and" => 2,
        "+" | "-" => 4,
        "*" => 5,
        _ => 3,
    };
    if power < minimum {
        out.push('(');
    }
    // Arithmetic associates left, and/or associate right, comparisons
    // require grouping. Preserve operand trees even under opaque calls.
    write(left, power + u8::from(power <= 3), out);
    out.push(' ');
    out.push_str(op);
    out.push(' ');
    write(right, power + u8::from(power >= 3), out);
    if power < minimum {
        out.push(')');
    }
}

fn binary(term: &Term) -> Option<(&'static str, &Term, &Term)> {
    if let Some((a, b)) = term.as_or() {
        return Some(("or", a, b));
    }
    if let Some((a, b)) = term.as_negation().and_then(Term::as_or) {
        return Some(("and", a.as_negation()?, b.as_negation()?));
    }
    let Kind::App(name, args) = term.kind() else {
        return None;
    };
    let [a, b] = args.as_slice() else { return None };
    // The parser lowers subtraction to addition of a product by -1.
    if name == "$int.add"
        && let Kind::App(mul, factors) = b.kind()
        && mul == "$int.mul"
        && let [unit, operand] = factors.as_slice()
        && matches!(unit.kind(), Kind::App(n, args) if n == "$int.-1" && args.is_empty())
    {
        return Some(("-", a, operand));
    }
    if crate::syntax::division::name(name).is_some() {
        return None;
    }
    Some((int_operator(name)?, a, b))
}
