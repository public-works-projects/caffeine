use super::polynomial::{Polynomial, number};
use super::real_value::decimal;
use caffeine_kernel::{Obligation, syntax::Expr};
use num_bigint::Sign;

const DEPTH: usize = 24;
const TEXT: usize = 2048;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Row {
    pub(super) poly: Polynomial,
    pub(super) equality: bool,
}

impl Row {
    pub(super) fn proved_by_norm(&self) -> bool {
        self.poly.is_constant() && !self.contradiction()
    }

    pub(super) fn negated(self) -> Option<Self> {
        if self.equality {
            return None;
        }
        let mut poly = self.poly.scale(&(-1).into())?;
        poly.add_term(Vec::new(), (-1).into())?;
        Some(Self {
            poly,
            equality: false,
        })
    }

    pub(super) fn contradiction(&self) -> bool {
        if !self.poly.is_constant() {
            return false;
        }
        let sign = self.poly.offset().sign();
        if self.equality {
            sign != Sign::NoSign
        } else {
            sign == Sign::Minus
        }
    }
}

#[derive(Clone)]
pub(super) struct SourceRow {
    pub(super) name: String,
    pub(super) origin: String,
    pub(super) row: Row,
}

pub(super) fn source_rows(goal: &Obligation) -> Vec<SourceRow> {
    let mut rows = ambient_rows(goal, usize::MAX, |_| true);
    if let Some(row) = as_row(goal, &goal.goal).and_then(Row::negated) {
        rows.push(SourceRow {
            name: "@goal".into(),
            origin: "Negated goal".into(),
            row,
        });
    }
    rows
}

pub(super) fn ambient_rows(
    goal: &Obligation,
    max_entries: usize,
    mut available: impl FnMut(&Expr) -> bool,
) -> Vec<SourceRow> {
    ambient_facts(goal, max_entries)
        .filter_map(|(name, origin, fact)| {
            if !available(fact) {
                return None;
            }
            Some(SourceRow {
                name,
                origin,
                row: as_row(goal, fact)?,
            })
        })
        .take(32)
        .collect()
}

pub(super) fn ambient_facts(
    goal: &Obligation,
    max_entries: usize,
) -> impl Iterator<Item = (String, String, &Expr)> {
    let premises = goal
        .hypotheses
        .iter()
        .take(max_entries)
        .filter(|(name, _)| identifier(name))
        .map(|(name, fact)| (name.clone(), format!("Premise {name}"), fact));
    let uses = goal
        .instances
        .iter()
        .take(max_entries)
        .enumerate()
        .filter_map(|(index, (pos, name, facts))| {
            let [fact] = facts.as_slice() else {
                return None;
            };
            Some((
                format!("@{}", index + 1),
                format!("use {name} at line {}", pos.line),
                fact,
            ))
        });
    premises.chain(uses)
}

pub(super) fn as_row(goal: &Obligation, fact: &Expr) -> Option<Row> {
    let (op, lhs, rhs) = match fact {
        Expr::Eq(lhs, rhs) => ("=", lhs.as_ref(), rhs.as_ref()),
        Expr::App(name, args) => {
            let [lhs, rhs] = args.as_slice() else {
                return None;
            };
            (operator(name)?, lhs, rhs)
        }
        Expr::Imp(body, end) if **end == Expr::False => return as_row(goal, body)?.negated(),
        _ => return None,
    };
    let (lhs, rhs) = if matches!(op, "<" | "<=") {
        (rhs, lhs)
    } else {
        (lhs, rhs)
    };
    if !matches!(op, "=" | "<" | "<=" | ">" | ">=") {
        return None;
    }
    let mut poly = polynomial(goal, lhs)?;
    poly.add_scaled(&polynomial(goal, rhs)?, &(-1).into())?;
    if matches!(op, "<" | ">") {
        poly.add_term(Vec::new(), (-1).into())?;
    }
    Some(Row {
        poly,
        equality: op == "=",
    })
}

pub(super) fn operator(name: &str) -> Option<&'static str> {
    Some(match name {
        "$int.add" => "+",
        "$int.mul" => "*",
        "$int.le" => "<=",
        "$int.lt" => "<",
        "$int.ge" => ">=",
        "$int.gt" => ">",
        _ => return None,
    })
}

pub(super) fn identifier(name: &str) -> bool {
    let mut chars = name.chars();
    chars.next().is_some_and(|c| c.is_alphabetic() || c == '_')
        && chars.all(|c| c.is_alphanumeric() || matches!(c, '_' | '!'))
}

pub(super) fn polynomial(goal: &Obligation, expr: &Expr) -> Option<Polynomial> {
    normalize(goal, expr, DEPTH)
}

fn normalize(goal: &Obligation, expr: &Expr, depth: usize) -> Option<Polynomial> {
    let depth = depth.checked_sub(1)?;
    match expr {
        Expr::Name(n) if n.starts_with("$int.") => Polynomial::constant(number(&n[5..])?),
        Expr::App(n, args) if matches!(n.as_str(), "$int.add" | "$int.mul") => {
            let [left, right] = args.as_slice() else {
                return None;
            };
            let mut left = normalize(goal, left, depth)?;
            let right = normalize(goal, right, depth)?;
            if n == "$int.mul" {
                return left.multiply(&right);
            }
            left.add_scaled(&right, &1.into())?;
            Some(left)
        }
        _ => {
            let (text, sort) = describe(goal, expr, depth)?;
            (sort == "Int").then(|| Polynomial::atom(text))
        }
    }
}

pub(in crate::session) fn rendered(goal: &Obligation, expr: &Expr) -> Option<String> {
    Some(describe(goal, expr, DEPTH)?.0)
}

pub(in crate::session) fn sort(goal: &Obligation, expr: &Expr) -> Option<String> {
    Some(describe(goal, expr, DEPTH)?.1)
}

fn describe(goal: &Obligation, expr: &Expr, depth: usize) -> Option<(String, String)> {
    let depth = depth.checked_sub(1)?;
    let (text, sort) = match expr {
        Expr::Name(n) if n.starts_with("$int.") => (number(&n[5..])?.to_string(), "Int".into()),
        Expr::Name(n) if n.starts_with("$real.") => {
            let value = crate::session::encode::scalar::RealLiteral::parse(n)?;
            (decimal(n).unwrap_or_else(|| value.source()), "Real".into())
        }
        Expr::Name(n) => application(goal, n, &[], depth)?,
        Expr::App(n, args) => application(goal, n, args, depth)?,
        Expr::Eq(lhs, rhs) => {
            let (a, sa) = describe(goal, lhs, depth)?;
            let (b, sb) = describe(goal, rhs, depth)?;
            if sa != sb {
                return None;
            }
            (format!("({a} = {b})"), "Bool".into())
        }
        Expr::False => ("false".into(), "Bool".into()),
        _ => return None,
    };
    (text.len() <= TEXT).then_some((text, sort))
}

fn application(
    goal: &Obligation,
    name: &str,
    args: &[Expr],
    depth: usize,
) -> Option<(String, String)> {
    if args.len() > 8 {
        return None;
    }
    let (texts, sorts): (Vec<_>, Vec<_>) = args
        .iter()
        .map(|e| describe(goal, e, depth))
        .collect::<Option<Vec<_>>>()?
        .into_iter()
        .unzip();
    if name.starts_with("$word.") {
        return super::word::application(name, &texts, &sorts);
    }
    if name.starts_with('$') {
        return scalar_application(name, &texts, &sorts);
    }
    if !identifier(name) {
        return None;
    }
    if args.is_empty()
        && let Some(sort) = goal.locals.get(name)
    {
        return Some((name.into(), sort.clone()));
    }
    let (inputs, output) = goal.signatures.get(name)?;
    if *inputs != sorts {
        return None;
    }
    let text = if texts.is_empty() {
        name.into()
    } else {
        format!("{name}({})", texts.join(", "))
    };
    Some((text, output.clone()))
}

fn scalar_application(name: &str, texts: &[String], sorts: &[String]) -> Option<(String, String)> {
    if let Some(conversion) = crate::parser::mixed::rank(name) {
        let [argument] = texts else {
            return None;
        };
        return (sorts == [conversion.input]).then(|| {
            (
                format!("{}({argument})", conversion.source),
                conversion.output.into(),
            )
        });
    }
    let call = if name == "$real.div" {
        Some("divReal")
    } else {
        caffeine_kernel::syntax::division::name(name)
    };
    // Integer measure expressions can come from the pre-elaboration
    // syntax. Resolve neutral operators only when both inputs are Int.
    if name == "$scalar.neg" && sorts == ["Int"] {
        return Some((format!("(-1 * {})", texts[0]), "Int".into()));
    }
    let scalar = name.strip_prefix("$scalar.").map(|op| format!("$int.{op}"));
    let is_real = name.starts_with("$real.");
    let infix = if is_real {
        crate::session::encode::scalar::operator(name)
    } else {
        operator(scalar.as_deref().unwrap_or(name))
    };
    if let Some(op) = call.or(infix) {
        let [a, b] = texts else {
            return None;
        };
        let domain = if is_real { "Real" } else { "Int" };
        if sorts != [domain, domain] {
            return None;
        }
        if call.is_some() {
            return Some((format!("{op}({a}, {b})"), domain.into()));
        }
        let sort = if matches!(op, "+" | "*") {
            domain
        } else {
            "Bool"
        };
        return Some((format!("({a} {op} {b})"), sort.into()));
    }
    None
}
