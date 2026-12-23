//! Resolve all references at one program point. Including a private row
//! anywhere in the certificate makes the entire conclusion private.
use super::{A, ArithmeticStep, Context, Expr, Rows, Term, UseError};
use crate::core::arithmetic::{Checker, Conversion, Failure, Rule};

pub(super) fn verify(
    scope: &Context<'_>,
    rows: &Rows<'_>,
    checker: &mut Checker,
    step: &ArithmeticStep,
    value: &Term,
    nodes: &mut usize,
) -> Result<bool, UseError> {
    let pos = step.pos;
    let mut depends_on_goal = false;
    let mut get = |name: &str| {
        let (term, private) = rows.lookup(name, pos)?;
        depends_on_goal |= private;
        Ok::<_, UseError>(term)
    };
    let mut factor = |expr: &Expr| operand(scope, step, expr, nodes);
    let (multiplier, dividend, divisor);
    let rule = match &step.rule {
        A::Norm => Rule::Norm,
        A::Word => Rule::Word,
        A::Integral => Rule::Conversion(Conversion::Integral(None)),
        A::IntegralFrom(name) => Rule::Conversion(Conversion::Integral(Some(get(name)?))),
        A::Split(split) => {
            multiplier = factor(&Expr::Name(split.variable.clone()))?;
            let left = arm(&split.left, &mut get)?;
            let right = arm(&split.right, &mut get)?;
            Rule::Split(&multiplier, &split.threshold, left, right)
        }
        A::Cast(name) => Rule::Conversion(Conversion::Cast(get(name)?)),
        A::Tighten(name) => Rule::Conversion(Conversion::Tighten(get(name)?)),
        A::FloorBounds => Rule::Conversion(Conversion::FloorBounds),
        A::FloorUnique(a, b) => Rule::Conversion(Conversion::FloorUnique(get(a)?, get(b)?)),
        A::Division(e) => {
            dividend = factor(&e.dividend)?;
            divisor = factor(&e.divisor)?;
            let guard = e
                .guard
                .as_deref()
                .map(|name| rows.guard(name, pos))
                .transpose()?;
            Rule::Division(e.convention, &e.law, &dividend, &divisor, guard)
        }
        A::Lin(inputs) => {
            let mut sum = Vec::with_capacity(inputs.len());
            for (weight, name) in inputs {
                sum.push((weight.as_str(), get(name)?));
            }
            Rule::Lin(sum)
        }
        A::Round(name, d) => Rule::Round(get(name)?, d),
        A::Product(a, b) => Rule::Product(get(a)?, get(b)?),
        A::Square(expr) => {
            multiplier = factor(expr)?;
            Rule::Square(&multiplier)
        }
        A::Scale(name, expr) => {
            multiplier = factor(expr)?;
            Rule::Scale(get(name)?, &multiplier)
        }
        A::Antisymm(a, b) => Rule::Antisymm(get(a)?, get(b)?),
    };
    checker.check(value, rule).map_err(|err| match err {
        Failure::Invalid(reason) => UseError::Malformed(pos.error(reason)),
        Failure::Limit => UseError::Limit,
    })?;
    Ok(depends_on_goal)
}

fn operand(
    scope: &Context<'_>,
    step: &ArithmeticStep,
    expr: &Expr,
    nodes: &mut usize,
) -> Result<Term, UseError> {
    let pos = step.pos;
    let term = scope.theory.env.lower(expr, &scope.locals, pos)?;
    super::super::account(&term, nodes)?;
    let scalar = term.sort() == "Int"
        || (term.sort() == "Real" && matches!(step.rule, A::Scale(..) | A::Square(_)));
    if !scalar || term.has_quantifier() {
        return Err(pos
            .error("expected a ground arithmetic operand of the required sort")
            .into());
    }
    Ok(term)
}

// MR-SPLIT. Each nonlocal reference goes through the common lookup, even
// at weight zero. The checker constructs the local row separately per arm.
fn arm<'a>(
    inputs: &'a [(String, String)],
    get: &mut impl FnMut(&str) -> Result<&'a Term, UseError>,
) -> Result<crate::core::arithmetic::Arm<'a>, UseError> {
    inputs
        .iter()
        .map(|(weight, name)| {
            let fact = if name == "@guard" {
                None
            } else {
                Some(get(name)?)
            };
            Ok((weight.as_str(), fact))
        })
        .collect()
}
