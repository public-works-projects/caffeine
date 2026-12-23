//! [Boute1992] §§2.1, 2.3 and 2.4. Change signs around the native
//! Euclidean pair. R-ARITH-06c fixes zero to quotient 0 and remainder n.
use super::view::Text;
use caffeine_kernel::syntax::{
    Expr,
    division::{self, Convention},
};

const EXPANSION_BYTES: usize = 128 * 1024;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Divisor {
    Zero,
    Nonzero,
    Unknown,
}

impl Divisor {
    pub(super) fn of(args: &[Expr]) -> Self {
        let [_, d] = args else {
            return Self::Unknown;
        };
        let name = match d {
            Expr::Name(name) => name,
            Expr::App(name, args) if args.is_empty() => name,
            _ => return Self::Unknown,
        };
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
pub(super) struct Division {
    convention: Convention,
    remainder: bool,
    source: &'static str,
}

impl Division {
    pub(super) fn parse(rank: &str) -> Option<Self> {
        let source = division::name(rank)?;
        [Convention::Euclid, Convention::Trunc, Convention::Floor]
            .into_iter()
            .find_map(|convention| {
                let remainder = rank == convention.remainder();
                (remainder || rank == convention.quotient()).then_some(Self {
                    convention,
                    remainder,
                    source,
                })
            })
    }

    pub(super) fn source(self) -> &'static str {
        self.source
    }

    pub(super) fn native(self, divisor: Divisor) -> bool {
        self.convention == Convention::Euclid && divisor == Divisor::Nonzero
    }

    pub(super) fn expand(
        self,
        args: Vec<Text>,
        divisor: Divisor,
        used: &mut usize,
        snapshot: bool,
    ) -> Result<Text, String> {
        let Ok([n, d]) = <[Text; 2]>::try_from(args) else {
            return Err(format!("{} needs two integer operands", self.source()));
        };
        let zero = Text::name("$int.0");
        if divisor == Divisor::Zero {
            return Ok(if self.remainder { n } else { zero });
        }
        if self.native(divisor) {
            return Ok(self.euclidean(&n, &d));
        }
        account(&n, &d, used)?;
        let nonzero = self.nonzero(&n, &d, &zero);
        let mut text = if divisor == Divisor::Unknown {
            let guard = Text::infix("=", "=", &d, &zero);
            let at_zero = if self.remainder { &n } else { &zero };
            Text::conditional(&guard, at_zero, &nonzero)
        } else {
            nonzero
        };
        // Schematic views are ordinary source, so their division calls will be
        // encoded again on re-entry. Anonymous snapshots reopen native heads.
        if !snapshot {
            text.caffeine = format!("{}({}, {})", self.source, n.caffeine, d.caffeine);
        }
        Ok(text)
    }

    fn nonzero(self, n: &Text, d: &Text, zero: &Text) -> Text {
        let native = self.euclidean(n, d);
        if self.convention == Convention::Euclid {
            return native;
        }
        let negative_dividend = negative(n);
        let (sign, alternate) = if self.convention == Convention::Trunc {
            (
                Text::infix(">=", ">=", n, zero),
                negative(&self.euclidean(&negative_dividend, d)),
            )
        } else {
            let swapped = self.euclidean(&negative_dividend, &negative(d));
            let alternate = if self.remainder {
                negative(&swapped)
            } else {
                swapped
            };
            (Text::infix(">", ">", d, zero), alternate)
        };
        Text::conditional(&sign, &native, &alternate)
    }

    fn euclidean(self, n: &Text, d: &Text) -> Text {
        let rank = if self.remainder {
            Convention::Euclid.remainder()
        } else {
            Convention::Euclid.quotient()
        };
        Text::euclidean(rank, n, d)
    }
}

fn negative(term: &Text) -> Text {
    Text::infix("*", "*", &Text::name("$int.-1"), term)
}

fn account(n: &Text, d: &Text, used: &mut usize) -> Result<(), String> {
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
            "Signed division expansion exceeds the {EXPANSION_BYTES}-byte query budget"
        ));
    }
    *used = next;
    Ok(())
}
