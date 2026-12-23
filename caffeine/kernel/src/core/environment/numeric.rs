use super::super::printing::{int_literal, int_operator, real_operator};
use super::{BOOL, Env, mixed, reserved_rank_name};
use crate::syntax::{DeclKind, Error, Pos, division, word};
use caffeine_rational::{Budget, Error as RationalError, Rational};

const REAL_LITERAL: usize = 1_000_000;
const REAL_LITERALS: usize = 16_000_000;

pub(super) fn scalar_name(name: &str) -> bool {
    name == "$scalar" || name.starts_with("$scalar.")
}

impl Env {
    pub(crate) fn reserved_numeric_name(name: &str) -> bool {
        matches!(name, "Real" | "divReal")
            || name.starts_with("$real.")
            || scalar_name(name)
            || mixed::reserved_source(name)
            || mixed::reserved_rank(name)
            || word::reserved(name)
    }

    pub(crate) fn invalid_numeric_declaration(name: &str, kind: &DeclKind) -> bool {
        Self::reserved_numeric_name(name)
            && !(name == "Real" && matches!(kind, DeclKind::Sort))
            && !((name.starts_with("$real.") || mixed::rank(name).is_some())
                && matches!(kind, DeclKind::Function(..)))
    }

    pub(super) fn validate_reserved_rank(
        &mut self,
        name: &str,
        kind: &DeclKind,
        pos: Pos,
    ) -> Result<(), Error> {
        if name == "Real" && !matches!(kind, DeclKind::Sort) {
            return Err(pos.error("`Real` is reserved for the mathematical reals"));
        }
        if scalar_name(name) {
            return Err(pos.error("scalar syntax names cannot be declared"));
        }
        if !reserved_rank_name(name) {
            return Ok(());
        }
        let DeclKind::Function(args, result) = kind else {
            return Err(pos.error("reserved builtin symbol requires a function rank"));
        };
        let valid = if let Some(sort) = name.strip_prefix("$ite.") {
            result == sort && args.as_slice() == [BOOL, sort, sort]
        } else if let Some(rank) = mixed::rank(name) {
            result == rank.output && args.as_slice() == [rank.input]
        } else if division::name(name).is_some() {
            result == "Int" && args.as_slice() == ["Int", "Int"]
        } else if name == "$real.div" {
            result == "Real" && args.as_slice() == ["Real", "Real"]
        } else if let Some(operator) = int_operator(name) {
            ranked_operator("Int", operator, args, result)
        } else if let Some(operator) = real_operator(name) {
            ranked_operator("Real", operator, args, result)
        } else if int_literal(name).is_some() {
            result == "Int" && args.is_empty()
        } else if let Some(literal) = name.strip_prefix("$real.") {
            if result == "Real" && args.is_empty() {
                return self.validate_real_literal(literal, pos);
            }
            false
        } else {
            false
        };
        if valid {
            Ok(())
        } else {
            Err(pos.error("invalid rank for a reserved builtin symbol"))
        }
    }

    // RR-LITERAL. [SMTLIBReals27], :values and :definition. Core uses one
    // canonical spelling for each exact rational, including integral reals.
    fn validate_real_literal(&mut self, literal: &str, pos: Pos) -> Result<(), Error> {
        let allowance = (REAL_LITERALS - self.real_literal_work).min(REAL_LITERAL);
        let mut work = Budget::new(allowance);
        let result = Rational::parse(literal, &mut work).and_then(|value| {
            // Parsing bounds the input and both magnitudes before formatting.
            work.spend(literal.len() + 1)?;
            if value.to_string() == literal {
                Ok(())
            } else {
                Err(RationalError::Invalid)
            }
        });
        self.real_literal_work += allowance - work.remaining();
        result.map_err(|error| match error {
            RationalError::Invalid => {
                pos.error("expected a canonical Real literal rank `numerator/denominator`")
            }
            RationalError::Limit => pos.error("Real literal validation limit exceeded"),
        })
    }
}

fn ranked_operator(sort: &str, operator: &str, args: &[String], result: &str) -> bool {
    let expected = if matches!(operator, "+" | "*") {
        sort
    } else {
        BOOL
    };
    result == expected && args == [sort, sort]
}

#[cfg(test)]
mod tests;
