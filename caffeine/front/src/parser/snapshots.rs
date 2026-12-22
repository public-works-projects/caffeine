//! Attach the verified observation while keeping the ordinary open theorem.
use caffeine_kernel::syntax::{DeclKind, Expr, ProofKind};
use std::collections::BTreeSet;

use super::{Document, Kind, Token};

pub(super) fn candidate(tokens: &[Token<'_>]) -> bool {
    let [.., show, goal, brace, end] = tokens else {
        return false;
    };
    if (show.kind, goal.kind, brace.kind, end.kind)
        != (
            Kind::Word("show"),
            Kind::Word("false"),
            Kind::Symbol("}"),
            Kind::End,
        )
    {
        return false;
    }
    let Some(theorem) = tokens.iter().position(|t| t.kind == Kind::Word("theorem")) else {
        return false;
    };
    tokens[theorem + 1].kind == Kind::Symbol("{")
        && !tokens[theorem + 2..]
            .iter()
            .any(|t| t.kind == Kind::Word("arith"))
        && !tokens[..theorem].iter().any(|t| {
            matches!(
                t.kind,
                Kind::Word("def" | "rule" | "spec" | "proof" | "postulate" | "todo" | "defined")
            )
        })
}

pub(super) fn attach(document: &mut Document, source: &str) {
    let Some((theorem, prefix)) = document.decls.split_last_mut() else {
        return;
    };
    let DeclKind::Theorem {
        params,
        requires,
        goal,
        proof,
    } = &mut theorem.kind
    else {
        return;
    };
    if !theorem.name.starts_with("$theorem.")
        || !params.is_empty()
        || !matches!(goal, Expr::False)
        || !matches!(&proof.kind, ProofKind::Close { uses, arithmetic, complete: false }
            if uses.is_empty() && arithmetic.is_empty())
        || !prefix.iter().all(|decl| {
            matches!(
                decl.kind,
                DeclKind::Sort | DeclKind::Function(..) | DeclKind::Data(_)
            )
        })
    {
        return;
    }

    let mut forbidden = BTreeSet::from(["Bool", "Int"]);
    for decl in prefix {
        forbidden.insert(&decl.name);
        if let DeclKind::Data(constructors) = &decl.kind {
            forbidden.extend(constructors.iter().map(|ctor| ctor.name.as_str()));
        }
    }
    let mut renamer = Binders {
        forbidden,
        active: Vec::new(),
        next: 0,
    };
    for (_, fact) in requires {
        renamer.rename(fact);
    }
    document.snapshot = Some(source.to_owned());
}

struct Binders<'a> {
    forbidden: BTreeSet<&'a str>,
    // Compare spellings from the input, and always resolve to the nearest binder.
    active: Vec<(String, Option<String>)>,
    next: usize,
}

impl Binders<'_> {
    fn rename(&mut self, expr: &mut Expr) {
        match expr {
            Expr::Name(name) => {
                if let Some((_, Some(replacement))) =
                    self.active.iter().rev().find(|(old, _)| old == name)
                {
                    name.clone_from(replacement);
                }
            }
            Expr::Forall(param, body) => {
                let original = param.name.clone();
                let collision = self.forbidden.contains(original.as_str())
                    || self.active.iter().any(|(old, _)| old == &original);
                let replacement = collision.then(|| {
                    // The lexical grammar cannot spell this name.
                    let fresh = format!("$snapshot.{}", self.next);
                    self.next += 1;
                    param.name.clone_from(&fresh);
                    fresh
                });
                self.active.push((original, replacement));
                self.rename(body);
                self.active.pop();
            }
            Expr::App(_, args) => {
                for arg in args {
                    self.rename(arg);
                }
            }
            Expr::Eq(a, b) | Expr::Or(a, b) | Expr::Imp(a, b) => {
                self.rename(a);
                self.rename(b);
            }
            Expr::False => {}
        }
    }
}
