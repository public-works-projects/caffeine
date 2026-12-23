use super::{Combination, Names, Polynomial, SourceRow};

pub(super) struct Consequence {
    pub(super) name: String,
    pub(super) line: String,
    pub(super) input: Combination,
}

impl Consequence {
    fn new(names: &mut Names<'_>, poly: Polynomial, rule: String) -> Self {
        let name = names.fresh();
        let line = format!("arith {name}: {} by {rule}", poly.display(false));
        let input = Combination::input(name.clone(), poly, 1);
        Self { name, line, input }
    }
}

pub(super) fn rows(
    source: &[SourceRow],
    names: &mut Names<'_>,
    squares: Vec<(Polynomial, String)>,
) -> Vec<Consequence> {
    let premises: Vec<_> = source.iter().filter(|row| row.name != "@goal").collect();
    let mut result = round(&premises, names);
    for (square, factor) in squares {
        result.push(Consequence::new(names, square, format!("square {factor}")));
    }
    let remaining = 24 - result.len();
    result.extend(products(&premises, names).into_iter().take(remaining));
    result
}

fn round(source: &[&SourceRow], names: &mut Names<'_>) -> Vec<Consequence> {
    let mut result = Vec::new();
    for premise in source {
        let original = &premise.row.poly;
        let reverse = if premise.row.equality {
            original.scale(&(-1).into())
        } else {
            None
        };
        for row in std::iter::once(original).chain(reverse.iter()) {
            if row.0.keys().any(|term| term.len() > 1) {
                continue;
            }
            if let Some((poly, divisor)) = row.round() {
                let rule = format!("round {} {divisor}", premise.name);
                result.push(Consequence::new(names, poly, rule));
            }
            if result.len() == 8 {
                return result;
            }
        }
    }
    result
}

fn products(source: &[&SourceRow], names: &mut Names<'_>) -> Vec<Consequence> {
    let candidates: Vec<_> = source
        .iter()
        .filter(|r| !r.row.equality && !r.row.poly.is_constant())
        .take(4)
        .collect();
    let mut result = Vec::new();
    for (index, a) in candidates.iter().enumerate() {
        for b in &candidates[index..] {
            if let Some(poly) = a.row.poly.multiply(&b.row.poly) {
                result.push(Consequence::new(
                    names,
                    poly,
                    format!("product {} {}", a.name, b.name),
                ));
            }
        }
    }
    result
}
