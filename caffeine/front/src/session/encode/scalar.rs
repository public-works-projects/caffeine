use caffeine_kernel::syntax::Expr;

pub(in crate::session) fn operator(name: &str) -> Option<&'static str> {
    match name {
        "$int.add" | "$real.add" => Some("+"),
        "$int.mul" | "$real.mul" => Some("*"),
        "$int.div" => Some("div"),
        "$int.mod" => Some("mod"),
        "$int.lt" | "$real.lt" => Some("<"),
        "$int.gt" | "$real.gt" => Some(">"),
        "$int.le" | "$real.le" => Some("<="),
        "$int.ge" | "$real.ge" => Some(">="),
        _ => None,
    }
}

pub(in crate::session) struct RealLiteral<'a> {
    numerator: &'a str,
    denominator: &'a str,
}

impl<'a> RealLiteral<'a> {
    pub(super) const ZERO: Self = Self {
        numerator: "0",
        denominator: "1",
    };

    pub(in crate::session) fn parse(name: &'a str) -> Option<Self> {
        let (numerator, denominator) = name.strip_prefix("$real.")?.split_once('/')?;
        let magnitude = numerator.strip_prefix('-').unwrap_or(numerator);
        if !digits(magnitude)
            || !digits(denominator)
            || denominator == "0"
            || numerator == "-0"
            || (numerator == "0" && denominator != "1")
        {
            return None;
        }
        Some(Self {
            numerator,
            denominator,
        })
    }

    pub(super) fn smt(&self) -> String {
        // The pinned worker parses signed decimal atoms as Real numerals.
        // Both operands of an exact quotient must be Real, including 1.0.
        if self.denominator == "1" {
            format!("{}.0", self.numerator)
        } else {
            format!("(/ {}.0 {}.0)", self.numerator, self.denominator)
        }
    }

    pub(super) fn is_zero(&self) -> bool {
        self.numerator == "0"
    }

    pub(in crate::session) fn source(&self) -> String {
        if self.denominator == "1" {
            format!("{}.0", self.numerator)
        } else {
            format!("divReal({}.0, {}.0)", self.numerator, self.denominator)
        }
    }
}

fn digits(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 1234
        && (s == "0" || !s.starts_with('0'))
        && s.bytes().all(|byte| byte.is_ascii_digit())
}

/// Arithmetic written inside a trigger has no kernel-lowered counterpart.
/// Fix its rank from checked argument sorts before rendering it.
pub(in crate::session) fn lower(
    name: &str,
    mut args: Vec<Expr>,
    sorts: &[String],
) -> Result<(Expr, String), String> {
    let operation = name
        .strip_prefix("$scalar.")
        .ok_or("Expected a scalar operator")?;
    let arity = if operation == "neg" { 1 } else { 2 };
    let sort = match sorts {
        [x] if arity == 1 => x,
        [x, y] if arity == 2 && x == y => x,
        _ => return Err("Trigger arithmetic requires operands of the same scalar sort".into()),
    };
    let prefix = match sort.as_str() {
        "Int" => "$int",
        "Real" => "$real",
        _ => return Err("Trigger arithmetic requires Int or Real operands".into()),
    };
    let (op, range) = match operation {
        "neg" => {
            let minus_one = if prefix == "$real" {
                "$real.-1/1"
            } else {
                "$int.-1"
            };
            args.insert(0, Expr::Name(minus_one.into()));
            ("mul", sort.as_str())
        }
        "add" | "mul" => (operation, sort.as_str()),
        "lt" | "le" | "gt" | "ge" => (operation, "Bool"),
        _ => return Err(format!("Unknown scalar operator '{name}' in trigger")),
    };
    Ok((Expr::App(format!("{prefix}.{op}"), args), range.into()))
}
