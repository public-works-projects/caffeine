mod decrease;
use super::environment::mixed;
use super::{Kind, Term};
use crate::syntax::{Expr, Param, word};
use std::collections::BTreeSet;
use std::fmt;

impl Term {
    // Cursor guards use source abbreviations. Keep the fully elaborated
    // statement printer unchanged and never simplify a double negation.
    pub(crate) fn guard_text(&self, reserved: &BTreeSet<String>) -> String {
        let mut text = String::new();
        let mut term = self;
        while let Kind::Imp(left, right) = term.kind()
            && matches!(right.kind(), Kind::False)
        {
            if matches!(left.kind(), Kind::False) {
                text.push_str("true");
                return text;
            }
            text.push_str("not ");
            term = left;
        }
        text.push_str(&term.display_in(reserved).to_string());
        text
    }

    pub(crate) fn display_in<'a>(
        &'a self,
        reserved: &'a BTreeSet<String>,
    ) -> impl fmt::Display + 'a {
        Display {
            term: self,
            reserved,
        }
    }

    fn reserve_names(&self, names: &mut BTreeSet<String>) {
        match self.kind() {
            Kind::Local(name) => {
                names.insert(name.clone());
            }
            Kind::App(name, args) => {
                names.insert(name.clone());
                for arg in args {
                    arg.reserve_names(names);
                }
            }
            Kind::Eq(a, b) | Kind::Or(a, b) | Kind::Imp(a, b) => {
                a.reserve_names(names);
                b.reserve_names(names);
            }
            Kind::Forall(_, body) => body.reserve_names(names),
            Kind::Bound(_) | Kind::False => (),
        }
    }

    pub(crate) fn to_expr(&self, reserved: &BTreeSet<String>) -> Expr {
        let mut names = reserved.clone();
        self.reserve_names(&mut names);
        self.reify(&mut Vec::new(), &mut names)
    }

    fn reify(&self, bound: &mut Vec<String>, names: &mut BTreeSet<String>) -> Expr {
        match self.kind() {
            Kind::Local(name) => Expr::Name(name.clone()),
            Kind::Bound(index) => {
                let name = bound
                    .iter()
                    .rev()
                    .nth(*index)
                    .expect("well-scoped Core term");
                Expr::Name(name.clone())
            }
            Kind::App(name, args) if args.is_empty() => Expr::Name(name.clone()),
            Kind::App(name, args) => Expr::App(
                name.clone(),
                args.iter().map(|arg| arg.reify(bound, names)).collect(),
            ),
            Kind::Eq(left, right) | Kind::Or(left, right) | Kind::Imp(left, right) => {
                let left = Box::new(left.reify(bound, names));
                let right = Box::new(right.reify(bound, names));
                match self.kind() {
                    Kind::Eq(..) => Expr::Eq(left, right),
                    Kind::Or(..) => Expr::Or(left, right),
                    _ => Expr::Imp(left, right),
                }
            }
            Kind::Forall(sort, body) => body.reify_forall(sort, bound, names),
            Kind::False => Expr::False,
        }
    }

    fn reify_forall(
        &self,
        sort: &str,
        bound: &mut Vec<String>,
        names: &mut BTreeSet<String>,
    ) -> Expr {
        let name = fresh_binder(names);
        bound.push(name.clone());
        let body = self.reify(bound, names);
        bound.pop();
        Expr::Forall(
            Param {
                name,
                sort: sort.to_string(),
            },
            Box::new(body),
        )
    }

    fn write_term(
        &self,
        out: &mut fmt::Formatter<'_>,
        bound: &mut Vec<String>,
        names: &mut BTreeSet<String>,
    ) -> fmt::Result {
        match self.kind() {
            Kind::Local(name) => out.write_str(name),
            Kind::Bound(index) => {
                if let Some(name) = bound.iter().rev().nth(*index) {
                    out.write_str(name)
                } else {
                    write!(out, "<bound {index}>")
                }
            }
            Kind::App(name, args) => write_application(name, args, out, bound, names),
            Kind::Eq(left, right) | Kind::Or(left, right) | Kind::Imp(left, right) => {
                let op = match self.kind() {
                    Kind::Eq(_, _) => " = ",
                    Kind::Or(_, _) => " or ",
                    _ => " implies ",
                };
                out.write_str("(")?;
                left.write_term(out, bound, names)?;
                out.write_str(op)?;
                right.write_term(out, bound, names)?;
                out.write_str(")")
            }
            Kind::Forall(sort, body) => {
                let name = fresh_binder(names);
                write!(out, "(forall {name}: {sort}. ")?;
                bound.push(name);
                body.write_term(out, bound, names)?;
                bound.pop();
                out.write_str(")")
            }
            Kind::False => out.write_str("false"),
        }
    }
}

fn write_application(
    name: &str,
    args: &[Term],
    out: &mut fmt::Formatter<'_>,
    bound: &mut Vec<String>,
    names: &mut BTreeSet<String>,
) -> fmt::Result {
    if let [guard, yes, no] = args
        && name.starts_with("$ite.")
    {
        out.write_str("(if ")?;
        guard.write_term(out, bound, names)?;
        out.write_str(" then ")?;
        yes.write_term(out, bound, names)?;
        out.write_str(" else ")?;
        no.write_term(out, bound, names)?;
        return out.write_str(")");
    }
    let name = crate::syntax::division::name(name).unwrap_or(name);
    let name = mixed::rank(name).map_or(name, |rank| rank.source);
    let name = if name == "$real.div" { "divReal" } else { name };
    let name = word::operator(name).unwrap_or(name);
    if args.is_empty() {
        return write_atom(name, out);
    }
    if let [left, right] = args
        && let Some(operator) = int_operator(name).or_else(|| real_operator(name))
    {
        out.write_str("(")?;
        left.write_term(out, bound, names)?;
        write!(out, " {operator} ")?;
        right.write_term(out, bound, names)?;
        return out.write_str(")");
    }
    out.write_str(name)?;
    out.write_str("(")?;
    for (index, arg) in args.iter().enumerate() {
        if index > 0 {
            out.write_str(", ")?;
        }
        arg.write_term(out, bound, names)?;
    }
    out.write_str(")")
}

fn write_atom(name: &str, out: &mut fmt::Formatter<'_>) -> fmt::Result {
    if let Some((width, value)) = word::literal(name) {
        return write!(out, "word({width}, {value})");
    }
    if let Some(number) = int_literal(name) {
        return out.write_str(number);
    }
    if let Some(ratio) = name.strip_prefix("$real.")
        && let Some((numerator, denominator)) = ratio.split_once('/')
    {
        return if denominator == "1" {
            write!(out, "{numerator}.0")
        } else {
            write!(out, "divReal({numerator}.0, {denominator}.0)")
        };
    }
    out.write_str(name)
}

pub(super) fn int_operator(name: &str) -> Option<&'static str> {
    ring_operator(name.strip_prefix("$int.")?)
}

pub(super) fn real_operator(name: &str) -> Option<&'static str> {
    ring_operator(name.strip_prefix("$real.")?)
}

fn ring_operator(operator: &str) -> Option<&'static str> {
    match operator {
        "add" => Some("+"),
        "mul" => Some("*"),
        "lt" => Some("<"),
        "le" => Some("<="),
        "gt" => Some(">"),
        "ge" => Some(">="),
        _ => None,
    }
}

pub(super) fn int_literal(name: &str) -> Option<&str> {
    let number = name.strip_prefix("$int.")?;
    let unsigned = number.strip_prefix('-').unwrap_or(number);
    let canonical = number == "0"
        || (!unsigned.starts_with('0')
            && !unsigned.is_empty()
            && unsigned.bytes().all(|b| b.is_ascii_digit()));
    canonical.then_some(number)
}

fn fresh_binder(names: &mut BTreeSet<String>) -> String {
    (0..)
        .map(|index| format!("v{index}"))
        .find(|name| names.insert(name.clone()))
        .expect("fresh binder")
}

impl fmt::Display for Term {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.display_in(&BTreeSet::new()).fmt(out)
    }
}

struct Display<'a> {
    term: &'a Term,
    reserved: &'a BTreeSet<String>,
}

impl fmt::Display for Display<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut names = self.reserved.clone();
        self.term.reserve_names(&mut names);
        self.term.write_term(out, &mut Vec::new(), &mut names)
    }
}
