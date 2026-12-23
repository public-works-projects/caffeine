//! RR-LITERAL. [SMTLIBReals27], Reals 2.7, :funs and :values.
//! The snapshot keeps native rational ANUM and closed native division
//! distinct. Carry the typed application to polynomial matching.
use super::ANUM;
use caffeine_kernel::syntax::Expr;
use caffeine_rational::{Budget, Rational};
use serde_json::Value;

pub(super) fn canonical(text: &str, work: &mut Budget) -> Option<String> {
    let rational = Rational::parse(text, work).ok()?;
    let canonical = rational.to_string();
    // Z3_get_numeral_string prints integral Real ANUM without a suffix.
    // Core keys retain /1, which keeps their sort explicit on re-entry.
    let captured = canonical.strip_suffix("/1").unwrap_or(&canonical);
    (captured == text).then_some(canonical)
}

pub(super) fn quotient(raw: &[Value], work: &mut Budget) -> Option<Expr> {
    let [numerator, divisor] = raw else {
        return None;
    };
    let numerator = literal(numerator, work)?;
    let divisor = literal(divisor, work)?;
    // Raw native division at zero lacks Caffeine's explicit completion.
    (divisor != "0/1").then(|| {
        Expr::App(
            "$real.div".into(),
            [numerator, divisor]
                .map(|value| Expr::Name(format!("$real.{value}")))
                .into(),
        )
    })
}

fn literal(node: &Value, work: &mut Budget) -> Option<String> {
    work.spend(1).ok()?;
    let [tag, text, kind, sort, args] = node.as_array()?.as_slice() else {
        return None;
    };
    if tag == "app" && kind.as_u64() == Some(ANUM) && sort == "Real" && args.as_array()?.is_empty()
    {
        canonical(text.as_str()?, work)
    } else {
        None
    }
}
