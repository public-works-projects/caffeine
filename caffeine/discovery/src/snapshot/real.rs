//! RR-LITERAL / RR-NORM. [SMTLIBReals27], Reals 2.7, :funs and :values.
//! A Z3 Real ANUM and a parsed literal division need distinct shapes.
use super::Expr;
use caffeine_rational::{Budget, Error, Rational};
use num_bigint::{BigUint, Sign};
use serde_json::Value;

pub(super) const ANUM: u64 = 512;
pub(super) const DIVISION: u64 = 522;
pub(super) const QUOTIENT: &str = "$snapshot.real-division";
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
    let Some((a, b)) = text.split_once(['.', '/']) else {
        return false;
    };
    super::declarations::integer(a) && !b.is_empty() && b.bytes().all(|b| b.is_ascii_digit())
}

fn source_number(text: &str, work: &mut Budget) -> Result<Rational, String> {
    if !spelling(text) {
        return Err("expected a Real literal in copied division".into());
    }
    Rational::parse(text, work).map_err(literal_error)
}

pub(super) fn source_literal(text: &str, work: &mut Budget) -> Result<String, String> {
    let numeral = source_number(text, work)?;
    Ok(format!("{PREFIX}{numeral}"))
}

pub(super) fn source_quotient(a: &str, b: &str, work: &mut Budget) -> Result<Expr, String> {
    let a = source_number(a, work)?;
    let b = source_number(b, work)?;
    divide_literals(&a, &b, work)?;
    Ok(Expr::app(
        QUOTIENT,
        vec![
            Expr::app(format!("{PREFIX}{a}"), vec![]),
            Expr::app(format!("{PREFIX}{b}"), vec![]),
        ],
    ))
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

pub(super) fn surface(head: &str) -> Option<String> {
    let value = head.strip_prefix(PREFIX)?;
    Some(match value.split_once('/')? {
        (numerator, "1") => format!("{numerator}.0"),
        _ => value.into(),
    })
}

fn quotient_args(raw: &[Value], work: &mut Budget) -> Result<(), String> {
    let [a, b] = raw else {
        return Err("copied literal division expects two Real numerals".into());
    };
    if let (Some(a), Some(b)) = (literal_node(a), literal_node(b)) {
        let a = captured_number(a, work)?;
        let b = captured_number(b, work)?;
        divide_literals(&a, &b, work)?;
        Ok(())
    } else {
        Err("copied literal division expects two Real numerals".into())
    }
}

pub(super) fn special(
    head: &str,
    kind: u64,
    sort: &str,
    raw: &[Value],
) -> Result<Option<String>, String> {
    let mut work = Budget::new(WORK);
    if head == "/" || kind == DIVISION {
        if head != "/" || kind != DIVISION || sort != "Real" {
            return Err("invalid captured Real division rank".into());
        }
        quotient_args(raw, &mut work)?;
        Ok(Some(QUOTIENT.into()))
    } else if kind == ANUM && sort == "Real" {
        if !raw.is_empty() {
            return Err("captured Real numeral unexpectedly has operands".into());
        }
        Ok(Some(format!(
            "{PREFIX}{}",
            captured_number(head, &mut work)?
        )))
    } else {
        Ok(None)
    }
}

fn literal_node(node: &Value) -> Option<&str> {
    let [tag, text, kind, sort, args] = node.as_array()?.as_slice() else {
        return None;
    };
    (tag == "app" && kind.as_u64() == Some(ANUM) && sort == "Real" && args.as_array()?.is_empty())
        .then(|| text.as_str())
        .flatten()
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
    let (numerator, denominator) = head.strip_prefix(PREFIX)?.split_once('/')?;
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
        Expr::App(head, args) => {
            if let Some((_, denominator)) =
                head.strip_prefix(PREFIX).and_then(|n| n.split_once('/'))
            {
                return BigUint::parse_bytes(denominator.as_bytes(), 10)
                    .is_some_and(|d| decimal_factors(d).is_none());
            }
            args.iter().any(expands)
        }
        Expr::Quant(quant) => {
            expands(&quant.body)
                || quant.head.patterns.iter().flatten().any(expands)
                || quant.head.no_patterns.iter().any(expands)
        }
        Expr::Bound(_) => false,
    }
}
