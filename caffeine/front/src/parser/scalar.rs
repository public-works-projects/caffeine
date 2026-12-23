use caffeine_kernel::syntax::{Decl, DeclKind, Expr, Pos};
use std::collections::BTreeSet;

#[derive(Default)]
pub(super) struct Scalars {
    pub(super) int_used: bool,
    pub(super) ite_used: bool,
    literals: BTreeSet<String>,
    operators: BTreeSet<&'static str>,
}

impl Scalars {
    pub(super) fn negative(&mut self, term: Expr) -> Expr {
        let minus_one = self.number("-1");
        self.operator("*", minus_one, term)
    }

    pub(super) fn number(&mut self, spelling: &str) -> Expr {
        self.int_used = true;
        let digits = spelling.trim_start_matches('-').trim_start_matches('0');
        let representation = if digits.is_empty() {
            "0".into()
        } else if spelling.starts_with('-') {
            format!("-{digits}")
        } else {
            digits.into()
        };
        let symbol = format!("$int.{representation}");
        self.literals.insert(symbol.clone());
        Expr::Name(symbol)
    }

    pub(super) fn division(&mut self, rank: &'static str) {
        self.int_used = true;
        self.operators.insert(rank);
    }

    pub(super) fn operator(&mut self, symbol: &str, left: Expr, right: Expr) -> Expr {
        Expr::App(self.register_operator(symbol).into(), vec![left, right])
    }

    pub(super) fn register_operator(&mut self, symbol: &str) -> &'static str {
        let rank = match symbol {
            "+" => "$int.add",
            "*" => "$int.mul",
            "<" => "$int.lt",
            "<=" => "$int.le",
            ">" => "$int.gt",
            ">=" => "$int.ge",
            _ => unreachable!("arithmetic parser only admits declared display operators"),
        };
        self.int_used = true;
        self.operators.insert(rank);
        rank
    }

    pub(super) fn declare(&self, decls: &mut Vec<Decl>) -> usize {
        let source = std::mem::take(decls);
        if self.int_used {
            decls.push(Decl {
                sort_params: Vec::new(),
                pos: Pos::default(),
                name: "Int".into(),
                kind: DeclKind::Sort,
            });
            for literal in &self.literals {
                decls.push(function(literal.clone(), Vec::new(), "Int"));
            }
            for &operator in &self.operators {
                let output = if matches!(operator, "$int.add" | "$int.mul")
                    || caffeine_kernel::syntax::division::name(operator).is_some()
                {
                    "Int"
                } else {
                    "Bool"
                };
                decls.push(function(
                    operator.into(),
                    vec!["Int".into(), "Int".into()],
                    output,
                ));
            }
            if self.ite_used {
                decls.push(ite("Int"));
            }
        }
        let mut synthetic = decls.len();
        for decl in source {
            let conditional = (self.ite_used
                && decl.sort_params.is_empty()
                && matches!(decl.kind, DeclKind::Sort | DeclKind::Data(_)))
            .then(|| ite(&decl.name));
            decls.push(decl);
            if let Some(rank) = conditional {
                decls.push(rank);
                synthetic += 1;
            }
        }
        synthetic
    }
}

fn ite(sort: &str) -> Decl {
    function(
        format!("$ite.{sort}"),
        vec!["Bool".into(), sort.into(), sort.into()],
        sort,
    )
}

fn function(name: String, inputs: Vec<String>, output: &str) -> Decl {
    Decl {
        sort_params: Vec::new(),
        pos: Pos::default(),
        name,
        kind: DeclKind::Function(inputs, output.into()),
    }
}
