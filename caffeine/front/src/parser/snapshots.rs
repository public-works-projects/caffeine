//! Read a verified observation as an open spec for solver inspection.
use caffeine_kernel::syntax::{Decl, DeclKind, Error, Expr, ProofKind};
use std::collections::BTreeSet;

use super::{Document, Kind, Parser, Token, edits::indent_before};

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
    let Some(spec) = tokens.iter().position(|t| t.kind == Kind::Word("spec")) else {
        return false;
    };
    tokens[spec + 1].kind == Kind::Symbol("{")
        && !tokens.iter().any(|t| {
            matches!(
                t.kind,
                Kind::Word("use" | "allow" | "arith" | "close" | "proof")
            )
        })
}

pub(super) fn read(parser: &mut Parser<'_>) -> Result<Decl, Error> {
    let start = parser.bump();
    if !parser.snapshot_preamble {
        return Err(start
            .pos
            .error("anonymous `spec` is only for a verified solver snapshot"));
    }
    parser.require_continuation(start.indent)?;
    parser.expect(Kind::Symbol("{"), "`{` before snapshot contents")?;
    let name = format!("$theorem.{}", parser.document.decls.len());
    let requires = parser.facts(&name)?;
    parser.expect(Kind::Word("show"), "`show false` to end the snapshot")?;
    parser.expect(Kind::Word("false"), "`false` as the snapshot goal")?;
    let brace = parser.current();
    if !parser.at(Kind::Symbol("}")) {
        return Err(parser.expected("`}` after the snapshot goal"));
    }
    let (indent, _) = indent_before(parser.source, start.start);
    let proof = parser
        .close_proof(&name, None, brace, format!("{indent}    "), None)?
        .proof;
    parser.bump();
    if !parser.at(Kind::End) {
        return Err(parser.expected("end of snapshot"));
    }
    Ok(Decl {
        sort_params: Vec::new(),
        pos: start.pos,
        name,
        kind: DeclKind::Theorem {
            params: Vec::new(),
            requires,
            goal: Expr::False,
            proof,
        },
    })
}

impl<'a> Parser<'a> {
    // The verified snapshot text retains the native division shape. The
    // ordinary Core tree receives only the exact value of these two numerals.
    pub(super) fn copied_real_quotient(&mut self) -> Result<Option<Expr>, Error> {
        if !self.snapshot_preamble {
            return Ok(None);
        }
        let left = self.index + usize::from(self.at(Kind::Symbol("-")));
        if !matches!(self.tokens[left].kind, Kind::RealNumber(_))
            || self.tokens.get(left + 1).map(|token| token.kind) != Some(Kind::Symbol("/"))
        {
            return Ok(None);
        }
        let pos = self.pos();
        let numerator = self.copied_real_operand()?;
        self.bump();
        let denominator = self.copied_real_operand()?;
        let rank = self
            .scalars
            .with_rational_budget(|work| {
                caffeine_discovery::snapshot::closed_real_quotient(numerator, denominator, work)
            })
            .map_err(|reason| pos.error(reason))?;
        Ok(Some(self.scalars.real_name(rank)))
    }

    fn copied_real_operand(&mut self) -> Result<&'a str, Error> {
        let start = self.current();
        let signed = self.eat(Kind::Symbol("-"));
        let numeral = self.current();
        if !matches!(numeral.kind, Kind::RealNumber(_)) || (signed && start.end != numeral.start) {
            return Err(self.expected("a signed Real literal in the copied quotient"));
        }
        self.bump();
        Ok(&self.source[start.start..numeral.end])
    }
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
        || !matches!(&proof.kind, ProofKind::Close { lines, complete: false } if lines.is_empty())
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
