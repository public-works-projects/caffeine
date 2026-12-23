//! RR-LITERAL and RR-DIV. [SMTLIBReals27], Reals 2.7, :funs and :values.
//! Raw solver quotients keep their SMT meaning. A repeating ANUM can only
//! re-enter the solver as a quotient, which is disclosed in the printed text.
use super::Expr;
use caffeine_rational::{Budget, Error, Rational};
use num_bigint::{BigUint, Sign};

pub(super) const ANUM: u64 = 512;
pub(super) const DIVISION: u64 = 522;
pub(super) const QUOTIENT: &str = "$snapshot.real-division";
pub(super) const SURFACE_QUOTIENT: &str = "divReal";
pub(super) const REPEATING_NOTE: &str =
    "// A repeating Real numeral will reopen as a divReal application.";
const PREFIX: &str = "$real.";
const WORK: usize = 1_000_000;

/// Interpret the two Real literal operands of a copied, closed division.
/// The copied tree retains the node while Core only receives its exact value.
pub fn closed_real_quotient(a: &str, b: &str, work: &mut Budget) -> Result<String, String> {
    let a = source_number(a, work)?;
    let b = source_number(b, work)?;
    let quotient = divide_literals(&a, &b, work)?;
    Ok(format!("{PREFIX}{quotient}"))
}

fn divide_literals(a: &Rational, b: &Rational, work: &mut Budget) -> Result<Rational, String> {
    if b.numerator().sign() != Sign::Plus {
        return Err("copied literal division requires a positive denominator".into());
    }
    // Introduce only width-valid inputs, then use metered wide multiplication.
    let limbs = [
        a.numerator(),
        a.denominator(),
        b.numerator(),
        b.denominator(),
    ]
    .into_iter()
    .map(|x| x.bits().div_ceil(32) as usize)
    .sum::<usize>();
    work.spend(1 + limbs).map_err(literal_error)?;
    let crossed = Rational::fraction(a.numerator().clone(), b.numerator().clone(), work)
        .map_err(literal_error)?;
    let scale = Rational::fraction(b.denominator().clone(), a.denominator().clone(), work)
        .map_err(literal_error)?;
    crossed.mul(&scale, work).map_err(literal_error)
}

pub(super) fn spelling(text: &str) -> bool {
    text.contains('.') && rational_spelling(text)
}

fn rational_spelling(text: &str) -> bool {
    let Some((a, b)) = text.split_once(['.', '/']) else {
        return false;
    };
    super::declarations::integer(a) && !b.is_empty() && b.bytes().all(|b| b.is_ascii_digit())
}

fn source_number(text: &str, work: &mut Budget) -> Result<Rational, String> {
    if !rational_spelling(text) {
        return Err("expected a Real literal in copied division".into());
    }
    Rational::parse(text, work).map_err(literal_error)
}

pub(super) fn source_literal(text: &str, work: &mut Budget) -> Result<String, String> {
    let numeral = source_number(text, work)?;
    Ok(format!("{PREFIX}{numeral}"))
}

fn literal_error(error: Error) -> String {
    match error {
        Error::Invalid => "invalid exact Real snapshot literal".into(),
        Error::Limit => "exact Real snapshot literal exceeds resource limits".into(),
    }
}

fn captured_number(text: &str, work: &mut Budget) -> Result<Rational, String> {
    let numeral = Rational::parse(text, work).map_err(literal_error)?;
    let canonical = if numeral.denominator().bits() == 1 {
        numeral.numerator().to_string()
    } else {
        numeral.to_string()
    };
    if canonical != text {
        return Err("noncanonical captured Real numeral".into());
    }
    Ok(numeral)
}

pub(super) fn surface(head: &str) -> Option<(String, bool)> {
    let (text, expands) = smt_number(head)?;
    if expands {
        let (a, b) = parts(head)?;
        Some((format!("{SURFACE_QUOTIENT}({a}.0, {b}.0)"), true))
    } else {
        Some((text, false))
    }
}

pub(super) fn special(
    head: &str,
    kind: u64,
    sort: &str,
    inputs: &[String],
) -> Result<Option<String>, String> {
    if head == "/" || kind == DIVISION {
        if head != "/" || kind != DIVISION || sort != "Real" || inputs != ["Real", "Real"] {
            return Err("invalid captured Real division rank".into());
        }
        Ok(Some(QUOTIENT.into()))
    } else if kind == ANUM && sort == "Real" {
        if !inputs.is_empty() {
            return Err("captured Real numeral unexpectedly has operands".into());
        }
        Ok(Some(format!(
            "{PREFIX}{}",
            captured_number(head, &mut Budget::new(WORK))?
        )))
    } else {
        Ok(None)
    }
}

pub(super) fn require_kind(head: &str, kind: u64, uses_real: bool) -> Result<(), String> {
    if uses_real && interpreted_kind(head).is_some_and(|expected| expected != kind) {
        Err(format!("invalid Real snapshot kind {kind} for '{head}'"))
    } else {
        Ok(())
    }
}

pub(super) fn check_declared_name(head: &str, uses_real: bool) -> Result<(), String> {
    if head == "/" || uses_real && interpreted_kind(head).is_some() {
        return Err(format!(
            "snapshot declaration '{head}' collides with a native Real operator"
        ));
    }
    Ok(())
}

fn interpreted_kind(head: &str) -> Option<u64> {
    Some(match head {
        "=" => 258,
        "ite" => 260,
        "<=" => 514,
        ">=" => 515,
        "<" => 516,
        ">" => 517,
        "+" => 518,
        "*" => 521,
        _ => return None,
    })
}

/// SMT spelling and whether the numeral introduces a native division.
pub(super) fn smt_number(head: &str) -> Option<(String, bool)> {
    let (numerator, denominator) = parts(head)?;
    let denominator_value = BigUint::parse_bytes(denominator.as_bytes(), 10)?;
    let Some((twos, fives)) = decimal_factors(denominator_value) else {
        return Some((format!("(/ {numerator}.0 {denominator}.0)"), true));
    };
    let scale = twos.max(fives);
    if scale == 0 {
        return Some((format!("{numerator}.0"), false));
    }
    let digits = numerator.strip_prefix('-').unwrap_or(numerator);
    let abs = BigUint::parse_bytes(digits.as_bytes(), 10)?;
    let product = (abs << (scale - twos)) * BigUint::from(5_u32).pow((scale - fives) as u32);
    let digits = product.to_string();
    let sign = if numerator.starts_with('-') { "-" } else { "" };
    let text = if let Some(split) = digits.len().checked_sub(scale).filter(|&i| i > 0) {
        let (prefix, tail) = digits.split_at(split);
        format!("{sign}{prefix}.{tail}")
    } else {
        format!("{sign}0.{digits:0>scale$}")
    };
    Some((text, false))
}

fn parts(head: &str) -> Option<(&str, &str)> {
    head.strip_prefix(PREFIX)?.split_once('/')
}

fn decimal_factors(mut denominator: BigUint) -> Option<(usize, usize)> {
    let twos = denominator.trailing_zeros()? as usize;
    denominator >>= twos;
    let mut fives = 0;
    while &denominator % 5_u32 == BigUint::ZERO {
        denominator /= 5_u32;
        fives += 1;
    }
    (denominator.bits() == 1).then_some((twos, fives))
}

pub(super) fn expands(term: &Expr) -> bool {
    match term {
        Expr::App(head, args) => repeating(head).is_some() || args.iter().any(expands),
        Expr::Quant(quant) => {
            expands(&quant.body)
                || quant.head.patterns.iter().flatten().any(expands)
                || quant.head.no_patterns.iter().any(expands)
        }
        Expr::Bound(_) => false,
    }
}

fn repeating(head: &str) -> Option<(&str, &str)> {
    let (numerator, denominator) = parts(head)?;
    let denominator_value = BigUint::parse_bytes(denominator.as_bytes(), 10)?;
    decimal_factors(denominator_value)
        .is_none()
        .then_some((numerator, denominator))
}

/// The one representational change allowed by source readback verification.
pub(super) fn expand_reentry(term: &mut Expr) {
    match term {
        Expr::App(head, args) => {
            if args.is_empty()
                && let Some((a, b)) = repeating(head)
            {
                *args = vec![
                    Expr::app(format!("{PREFIX}{a}/1"), vec![]),
                    Expr::app(format!("{PREFIX}{b}/1"), vec![]),
                ];
                *head = QUOTIENT.into();
            } else {
                args.iter_mut().for_each(expand_reentry);
            }
        }
        Expr::Bound(_) => (),
        Expr::Quant(quant) => {
            expand_reentry(&mut quant.body);
            for term in quant
                .head
                .patterns
                .iter_mut()
                .flatten()
                .chain(&mut quant.head.no_patterns)
            {
                expand_reentry(term);
            }
        }
    }
}
