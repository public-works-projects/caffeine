//! [Boute1992] §§2.1, 2.3 and 2.4. Change signs around the native
//! Euclidean pair. The shared zero branch uses that pair on the original inputs.
use super::view::Text;
use caffeine_kernel::syntax::division::{self, Convention};

const EXPANSION_BYTES: usize = 128 * 1024;

#[derive(Clone, Copy)]
pub(super) struct Division {
    convention: Convention,
    remainder: bool,
    source: &'static str,
}

impl Division {
    pub(super) fn parse(rank: &str) -> Option<Self> {
        let source = division::name(rank)?;
        [Convention::Trunc, Convention::Floor]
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

    pub(super) fn expand(self, args: &[Text], used: &mut usize) -> Result<Text, String> {
        let [n, d] = args else {
            return Err(format!("{} needs two integer operands", self.source()));
        };
        account(n, d, used)?;
        let zero = Text::name("$int.0");
        let fallback = self.euclidean(n, d);
        let zero_divisor = Text::infix("=", "=", d, &zero);
        let negative_dividend = negative(n);
        let (sign, alternate) = if self.convention == Convention::Trunc {
            (
                Text::infix(">=", ">=", n, &zero),
                negative(&self.euclidean(&negative_dividend, d)),
            )
        } else {
            let swapped = self.euclidean(&negative_dividend, &negative(d));
            let alternate = if self.remainder {
                negative(&swapped)
            } else {
                swapped
            };
            (Text::infix(">", ">", d, &zero), alternate)
        };
        let nonzero = Text::conditional(&sign, &fallback, &alternate);
        Ok(Text::conditional(&zero_divisor, &fallback, &nonzero))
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
    // Flooring's divisor occurs at most five times in each view. Include a
    // fixed allowance for the operators, literals, and delimiters.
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
