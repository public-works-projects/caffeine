//! [Boute1992] §§2.1, 2.3 and 2.4. Change signs around the native
//! Euclidean pair. R-ARITH-06c fixes zero to quotient 0 and remainder n.
//! RR-DIV fixes Real division to 0 at zero, where [SMTLIBReals27]
//! leaves the native operation unconstrained.
use super::{scalar::RealLiteral, view::Text};
use caffeine_kernel::syntax::{
    Expr,
    division::{self, Convention},
};

#[cfg(test)]
mod tests;

const EXPANSION_BYTES: usize = 128 * 1024;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Divisor {
    Zero,
    Nonzero,
    Unknown,
}

impl Divisor {
    fn integer(name: &str) -> Self {
        let Some(number) = name.strip_prefix("$int.") else {
            return Self::Unknown;
        };
        let digits = number.strip_prefix('-').unwrap_or(number);
        if digits == "0" {
            Self::Zero
        } else if !digits.is_empty() && digits.bytes().all(|digit| digit.is_ascii_digit()) {
            Self::Nonzero
        } else {
            Self::Unknown
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Division {
    Integer {
        convention: Convention,
        remainder: bool,
        source: &'static str,
    },
    Real,
}

impl Division {
    pub(super) fn parse(rank: &str) -> Option<Self> {
        if rank == "$real.div" {
            return Some(Self::Real);
        }
        let source = division::name(rank)?;
        [Convention::Euclid, Convention::Trunc, Convention::Floor]
            .into_iter()
            .find_map(|convention| {
                let remainder = rank == convention.remainder();
                (remainder || rank == convention.quotient()).then_some(Self::Integer {
                    convention,
                    remainder,
                    source,
                })
            })
    }

    pub(super) fn source(self) -> &'static str {
        match self {
            Self::Integer { source, .. } => source,
            Self::Real => "divReal",
        }
    }

    pub(super) fn divisor(self, args: &[Expr]) -> Divisor {
        let [_, d] = args else {
            return Divisor::Unknown;
        };
        let name = match d {
            Expr::Name(name) => name,
            Expr::App(name, args) if args.is_empty() => name,
            _ => return Divisor::Unknown,
        };
        match self {
            Self::Integer { .. } => Divisor::integer(name),
            Self::Real => match RealLiteral::parse(name) {
                Some(literal) if literal.is_zero() => Divisor::Zero,
                Some(_) => Divisor::Nonzero,
                None => Divisor::Unknown,
            },
        }
    }

    pub(super) fn native(self, divisor: Divisor) -> bool {
        divisor == Divisor::Nonzero
            && matches!(
                self,
                Self::Real
                    | Self::Integer {
                        convention: Convention::Euclid,
                        ..
                    }
            )
    }

    pub(super) fn expand(
        self,
        args: Vec<Text>,
        divisor: Divisor,
        used: &mut usize,
        snapshot: bool,
    ) -> Result<Text, String> {
        let real = matches!(self, Self::Real);
        let Ok([n, d]) = <[Text; 2]>::try_from(args) else {
            let sort = if real { "Real" } else { "Int" };
            return Err(format!("{} needs two {sort} operands", self.source()));
        };
        let zero = if real {
            Text::real_literal(RealLiteral::ZERO)
        } else {
            Text::name("$int.0")
        };
        let remainder = matches!(
            self,
            Self::Integer {
                remainder: true,
                ..
            }
        );
        if divisor == Divisor::Zero {
            return Ok(if remainder { n } else { zero });
        }
        if self.native(divisor) {
            return Ok(self.nonzero(&n, &d, &zero));
        }
        let domain = if real { "Real" } else { "Signed" };
        account(&n, &d, used, domain)?;
        let nonzero = self.nonzero(&n, &d, &zero);
        let mut text = if divisor == Divisor::Unknown {
            let guard = Text::infix("=", "=", &d, &zero);
            let at_zero = if remainder { &n } else { &zero };
            Text::conditional(&guard, at_zero, &nonzero)
        } else {
            nonzero
        };
        // Schematic views are ordinary source, so their division calls will be
        // encoded again on re-entry. Anonymous snapshots reopen native heads.
        if !snapshot {
            text.caffeine = format!("{}({}, {})", self.source(), n.caffeine, d.caffeine);
        }
        Ok(text)
    }

    fn nonzero(self, n: &Text, d: &Text, zero: &Text) -> Text {
        let Self::Integer {
            convention,
            remainder,
            ..
        } = self
        else {
            return Text::binary_call(self.source(), "/", n, d);
        };
        let rank = if remainder {
            Convention::Euclid.remainder()
        } else {
            Convention::Euclid.quotient()
        };
        let euclidean = |n: &Text, d: &Text| Text::euclidean(rank, n, d);
        let native = euclidean(n, d);
        if convention == Convention::Euclid {
            return native;
        }
        let negative_dividend = negative(n);
        let (sign, alternate) = if convention == Convention::Trunc {
            (
                Text::infix(">=", ">=", n, zero),
                negative(&euclidean(&negative_dividend, d)),
            )
        } else {
            let swapped = euclidean(&negative_dividend, &negative(d));
            let alternate = if remainder {
                negative(&swapped)
            } else {
                swapped
            };
            (Text::infix(">", ">", d, zero), alternate)
        };
        Text::conditional(&sign, &native, &alternate)
    }
}

fn negative(term: &Text) -> Text {
    Text::infix("*", "*", &Text::name("$int.-1"), term)
}

fn account(n: &Text, d: &Text, used: &mut usize, domain: &str) -> Result<(), String> {
    // Each operand occurs at most five times across the zero guard and sign
    // transforms in each view. Include operators, literals and delimiters.
    let estimate = [n, d]
        .into_iter()
        .flat_map(|term| [term.smt.len(), term.caffeine.len()])
        .fold(0usize, usize::saturating_add)
        .saturating_mul(5)
        .saturating_add(512);
    let next = used.saturating_add(estimate);
    if next > EXPANSION_BYTES {
        return Err(format!(
            "{domain} division expansion exceeds the {EXPANSION_BYTES}-byte query budget"
        ));
    }
    *used = next;
    Ok(())
}
