use super::{Kind, Term};
use crate::syntax::{Expr, Param};
use std::collections::BTreeSet;
use std::fmt;

impl Term {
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
    out.write_str(name)?;
    if args.is_empty() {
        return Ok(());
    }
    out.write_str("(")?;
    for (index, arg) in args.iter().enumerate() {
        if index > 0 {
            out.write_str(", ")?;
        }
        arg.write_term(out, bound, names)?;
    }
    out.write_str(")")
}

fn fresh_binder(names: &mut BTreeSet<String>) -> String {
    (0..)
        .map(|index| format!("v{index}"))
        .find(|name| names.insert(name.clone()))
        .expect("fresh binder")
}

impl fmt::Display for Term {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut names = BTreeSet::new();
        self.reserve_names(&mut names);
        self.write_term(out, &mut Vec::new(), &mut names)
    }
}
