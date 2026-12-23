use super::mixed::Conversion;
use caffeine_kernel::syntax::{Decl, DeclKind, Error, Expr, Pos, division};
use caffeine_rational::{Budget, Error as RationalError, Rational};
use std::collections::BTreeSet;

#[derive(Default)]
pub(super) struct Scalars {
    pub(super) int_used: bool,
    pub(super) real_used: bool,
    pub(super) ite_used: bool,
    literals: BTreeSet<String>,
    real_literals: BTreeSet<String>,
    operators: BTreeSet<&'static str>,
    shared: BTreeSet<&'static str>,
    conversions: BTreeSet<Conversion>,
    real_division_used: bool,
    negative_used: bool,
    rational_spent: usize,
}

const LITERAL_WORK: usize = 1_000_000;
const DOCUMENT_WORK: usize = 16_000_000;
pub(super) const DIV_REAL: &str = "divReal";
pub(super) const REAL_DIVISION_RANK: &str = "$real.div";

impl Scalars {
    pub(super) fn negative(&mut self, term: Expr) -> Expr {
        self.literals.insert("$int.-1".into());
        self.register_operator("*");
        self.shared.insert("mul");
        self.negative_used = true;
        Expr::App("$scalar.neg".into(), vec![term])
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

    pub(super) fn real_division(&mut self) {
        self.real_used = true;
        self.real_division_used = true;
    }

    pub(super) fn conversion(&mut self, operator: Conversion) {
        self.int_used = true;
        self.real_used = true;
        self.conversions.insert(operator);
    }

    pub(super) fn operator(&mut self, symbol: &str, left: Expr, right: Expr) -> Expr {
        let rank = self.register_operator(symbol);
        let suffix = &rank["$int.".len()..];
        self.shared.insert(suffix);
        Expr::App(format!("$scalar.{suffix}"), vec![left, right])
    }

    pub(super) fn real_number(
        &mut self,
        spelling: &str,
        negative: bool,
        pos: Pos,
    ) -> Result<Expr, Error> {
        let canonical = self.rational_pair(spelling, negative, pos)?;
        let symbol = format!("$real.{canonical}");
        self.real_used = true;
        self.real_literals.insert(symbol.clone());
        Ok(Expr::Name(symbol))
    }

    // RR-LITERAL. SMT-LIB Reals 2.7 [SMTLIBReals27], :values and :definition.
    // Decimal source tokens use the exact coefficient representation.
    pub(super) fn rational_pair(
        &mut self,
        spelling: &str,
        negative: bool,
        pos: Pos,
    ) -> Result<String, Error> {
        self.with_rational_budget(|work| {
            signed_decimal(spelling, negative, work).map(|value| value.to_string())
        })
        .map_err(|error| rational_error(error, pos))
    }

    pub(super) fn rational_quotient(
        &mut self,
        left: (&str, bool),
        right: (&str, bool),
        pos: Pos,
    ) -> Result<String, Error> {
        self.with_rational_budget(|work| {
            let numerator = signed_decimal(left.0, left.1, work)?;
            let denominator = signed_decimal(right.0, right.1, work)?;
            Ok(numerator.div(&denominator, work)?.to_string())
        })
        .map_err(|error| rational_error(error, pos))
    }

    fn with_rational_budget<T>(&mut self, action: impl FnOnce(&mut Budget) -> T) -> T {
        let available = (DOCUMENT_WORK - self.rational_spent).min(LITERAL_WORK);
        let mut work = Budget::new(available);
        let result = action(&mut work);
        self.rational_spent += available - work.remaining();
        result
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

    pub(super) fn declare(mut self, decls: &mut Vec<Decl>) -> usize {
        let source = std::mem::take(decls);
        if self.int_used {
            let operators = self.operators.into_iter().map(str::to_owned);
            declare_scalar(decls, "Int", self.literals, operators, self.ite_used);
        }
        if self.real_used {
            if self.negative_used {
                self.real_literals.insert("$real.-1/1".into());
            }
            let operators = self.shared.into_iter().map(|op| format!("$real.{op}"));
            declare_scalar(decls, "Real", self.real_literals, operators, self.ite_used);
        }
        if self.real_division_used {
            decls.push(function(
                REAL_DIVISION_RANK.into(),
                vec!["Real".into(), "Real".into()],
                "Real",
            ));
        }
        for conversion in self.conversions {
            decls.push(function(
                conversion.rank.into(),
                vec![conversion.input.into()],
                conversion.output,
            ));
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

fn signed_decimal(
    spelling: &str,
    negative: bool,
    work: &mut Budget,
) -> Result<Rational, RationalError> {
    let value = Rational::parse(spelling, work)?;
    if negative {
        value.negate(work)
    } else {
        Ok(value)
    }
}

fn rational_error(error: RationalError, pos: Pos) -> Error {
    pos.error(match error {
        RationalError::Invalid => "invalid Real decimal literal or arithmetic weight",
        RationalError::Limit => {
            "rational literal or arithmetic weight exceeds the size or work limit"
        }
    })
}

fn declare_scalar(
    decls: &mut Vec<Decl>,
    sort: &str,
    literals: impl IntoIterator<Item = String>,
    operators: impl IntoIterator<Item = String>,
    conditional: bool,
) {
    decls.push(Decl {
        sort_params: Vec::new(),
        pos: Pos::default(),
        name: sort.into(),
        kind: DeclKind::Sort,
    });
    for literal in literals {
        decls.push(function(literal, Vec::new(), sort));
    }
    for operator in operators {
        let (_, suffix) = operator.split_once('.').expect("internal scalar operator");
        let output = if matches!(suffix, "add" | "mul") || division::name(&operator).is_some() {
            sort
        } else {
            "Bool"
        };
        decls.push(function(operator, vec![sort.into(), sort.into()], output));
    }
    if conditional {
        decls.push(ite(sort));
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
