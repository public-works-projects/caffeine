//! Small exact constants suffice for concrete binder and sign controls.
//! Overflow or unsupported forms leave the value symbolic.
use caffeine_kernel::syntax::division;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum Number {
    Int(i128),
    Real(i128, i128),
}

impl Number {
    pub(super) fn read(name: &str) -> Option<Self> {
        if let Some(integer) = name.strip_prefix("$int.") {
            return integer.parse().ok().map(Self::Int);
        }
        let (a, b) = name.strip_prefix("$real.")?.split_once('/')?;
        real(a.parse().ok()?, b.parse().ok()?)
    }

    pub(super) fn compare(self, other: Self) -> Option<std::cmp::Ordering> {
        match (self, other) {
            (Self::Int(a), Self::Int(b)) => Some(a.cmp(&b)),
            (Self::Real(a, b), Self::Real(c, d)) => Some(a.checked_mul(d)?.cmp(&c.checked_mul(b)?)),
            _ => None,
        }
    }
}

fn real(n: i128, d: i128) -> Option<Number> {
    if d == 0 {
        return None;
    }
    if d < 0 {
        return real(n.checked_neg()?, d.checked_neg()?);
    }
    let (mut a, mut b) = (n.unsigned_abs(), d as u128);
    while b != 0 {
        (a, b) = (b, a % b);
    }
    let gcd = i128::try_from(a).ok()?;
    Some(Number::Real(n / gcd, d / gcd))
}

pub(super) fn division_head(head: &str) -> bool {
    head == "$real.div" || division::name(head).is_some()
}

pub(super) fn operation(head: &str, args: &[Option<Number>]) -> Option<Number> {
    use Number::*;
    if let ("$scalar.neg", [Some(n)]) = (head, args) {
        return match n {
            Int(a) => Some(Int(a.checked_neg()?)),
            Real(a, b) => real(a.checked_neg()?, *b),
        };
    }
    let [Some(a), Some(b)] = args else {
        return None;
    };
    let operator = head.split_once('.')?.1;
    match (*a, *b) {
        (Int(a), Int(b)) => integer(operator, a, b).map(Int),
        (Real(a, b), Real(c, d)) => match operator {
            "add" => real(
                a.checked_mul(d)?.checked_add(b.checked_mul(c)?)?,
                b.checked_mul(d)?,
            ),
            "mul" => real(a.checked_mul(c)?, b.checked_mul(d)?),
            "div" if c != 0 => real(a.checked_mul(d)?, b.checked_mul(c)?),
            _ => None,
        },
        _ => None,
    }
}

fn integer(operator: &str, a: i128, b: i128) -> Option<i128> {
    match operator {
        "add" => a.checked_add(b),
        "mul" => a.checked_mul(b),
        "div" => a.checked_div_euclid(b),
        "mod" => a.checked_rem_euclid(b),
        "divTrunc" => a.checked_div(b),
        "remTrunc" => a.checked_rem(b),
        "divFloor" | "modFloor" => {
            let q = a.checked_div(b)?;
            let r = a.checked_rem(b)?;
            let adjust = r != 0 && (a < 0) != (b < 0);
            if operator == "divFloor" {
                q.checked_sub(i128::from(adjust))
            } else if adjust {
                r.checked_add(b)
            } else {
                Some(r)
            }
        }
        _ => None,
    }
}

pub(super) fn comparison(head: &str) -> Option<(bool, bool)> {
    let (rank, operator) = head.split_once('.')?;
    if !matches!(rank, "$int" | "$real" | "$scalar") {
        return None;
    }
    match operator {
        "lt" => Some((false, false)),
        "le" => Some((false, true)),
        "gt" => Some((true, false)),
        "ge" => Some((true, true)),
        _ => None,
    }
}
