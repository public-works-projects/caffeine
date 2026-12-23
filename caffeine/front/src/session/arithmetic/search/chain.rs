//! R-ARITH-05. [RocqMicromega91] Rocq 9.1 Micromega, nra and nia.
//! Generate products of established nonnegative rows. Here a goal with
//! three or four factors selects a balanced tree of depth at most two.
use super::{
    BigInt, Names, Obligation, Polynomial, Proof, SourceRow, Weights, as_row, linear_line, rendered,
};

struct Bound {
    name: String,
    row: Polynomial,
    minimum: BigInt,
    factors: String,
}

fn input(sources: &[SourceRow], factor: &str) -> Option<Bound> {
    sources
        .iter()
        .filter_map(|source| {
            if source.name == "@goal" || source.row.equality {
                return None;
            }
            let row = &source.row.poly;
            let (key, coefficient) = row.0.last_key_value()?;
            let minimum = -row.offset();
            if key.as_slice() != [factor]
                || coefficient != &BigInt::from(1)
                || minimum < BigInt::ZERO
                || row.0.keys().filter(|k| !k.is_empty()).count() != 1
            {
                return None;
            }
            Some(Bound {
                name: source.name.clone(),
                row: row.clone(),
                minimum,
                factors: factor.to_owned(),
            })
        })
        .max_by(|a, b| a.minimum.cmp(&b.minimum))
}

impl Bound {
    fn shifted(&self) -> String {
        if self.minimum == BigInt::ZERO {
            self.factors.clone()
        } else {
            format!("({} - {})", self.factors, self.minimum)
        }
    }
}

// (A-a)(B-b) + b(A-a) + a(B-b) = AB-ab. Both weights are
// nonnegative. The intermediate lower bound must precede its next use.
fn combine(
    a: &Bound,
    b: &Bound,
    names: &mut Names<'_>,
    proof: &mut Proof,
    target: Option<(&Polynomial, &str)>,
) -> Option<Bound> {
    let mut row = a.row.multiply(&b.row)?;
    row.add_scaled(&a.row, &b.minimum)?;
    row.add_scaled(&b.row, &a.minimum)?;
    let minimum = &a.minimum * &b.minimum;
    let factors = format!("{} * {}", a.factors, b.factors);
    let conclusion = if let Some((expected, text)) = target {
        let mut difference = expected.clone();
        difference.add_scaled(&row, &(-1).into())?;
        if !difference.is_constant() || difference.offset() < BigInt::ZERO {
            return None;
        }
        text.to_owned()
    } else {
        row.display(false)
    };
    // Zero minima need no separate linear combination.
    if a.minimum == BigInt::ZERO && b.minimum == BigInt::ZERO {
        let name = names.fresh();
        proof.push(format!(
            "arith {name}: {conclusion} by product {} {}",
            a.name, b.name
        ));
        return Some(Bound {
            name,
            row,
            minimum,
            factors,
        });
    }
    let product_name = names.fresh();
    let name = names.fresh();
    let mut weights = Weights::from([(product_name.clone(), BigInt::from(1))]);
    for (fact, weight) in [(&a.name, &b.minimum), (&b.name, &a.minimum)] {
        if weight > &BigInt::ZERO {
            *weights.entry(fact.clone()).or_default() += weight;
        }
    }
    proof.push(format!(
        "arith {product_name}: {} * {} >= 0 by product {} {}",
        a.shifted(),
        b.shifted(),
        a.name,
        b.name
    ));
    proof.push(linear_line(&name, &conclusion, &weights));
    Some(Bound {
        name,
        row,
        minimum,
        factors,
    })
}

pub(super) fn prove(
    goal: &Obligation,
    sources: &[SourceRow],
    names: &mut Names<'_>,
) -> Option<Proof> {
    let target = as_row(goal, &goal.goal)?;
    let (factors, coefficient) = target.poly.0.last_key_value()?;
    if target.equality || !(3..=4).contains(&factors.len()) || coefficient != &BigInt::from(1) {
        return None;
    }
    let text = rendered(goal, &goal.goal)?;
    let inputs = factors
        .iter()
        .map(|f| input(sources, f))
        .collect::<Option<Vec<_>>>()?;
    let mut proof = Proof::new();
    let first = combine(&inputs[0], &inputs[1], names, &mut proof, None)?;
    let second;
    let right = if inputs.len() == 3 {
        &inputs[2]
    } else if factors[..2] == factors[2..] {
        &first
    } else {
        second = combine(&inputs[2], &inputs[3], names, &mut proof, None)?;
        &second
    };
    combine(
        &first,
        right,
        names,
        &mut proof,
        Some((&target.poly, &text)),
    )?;
    Some(proof)
}

#[cfg(test)]
mod tests {
    use crate::parser;
    use crate::session::arithmetic::{Names, source::source_rows};
    use caffeine_kernel::{check, close_cases};

    fn attempt(target: &str, premises: &str) -> Option<Vec<String>> {
        let source = format!(
            "spec demo(x: Int, y: Int, z: Int, w: Int) {{
    {premises}
    show {target}
}}
proof demo {{
    close
}}"
        );
        let doc = parser::parse(&source).unwrap();
        let goal = close_cases(&doc.decls, "demo").unwrap().remove(0).goal;
        let mut names = Names {
            goal: &goal,
            next: 0,
        };
        let lines = super::prove(&goal, &source_rows(&goal), &mut names)?;
        let edit = parser::insert(&source, &doc.slots[0], &lines);
        let checked = parser::parse(&edit).unwrap();
        assert!(check(&checked.decls, None).is_ok(), "{edit}");
        Some(lines)
    }

    #[test]
    fn two_levels_allow_weakening_and_reuse() {
        let facts = "a: x >= 2\n    b: y >= 3\n    c: z >= 4\n    d: w >= 5";
        let lines = attempt("x*y*z*w >= 119", facts).unwrap();
        assert_eq!(lines.len(), 6);
        assert!(attempt("x*y*z*w >= 121", facts).is_none());
        let repeated = attempt("x*x*x*x >= 16", facts).unwrap();
        assert_eq!(repeated.len(), 4);
        assert!(repeated[1].contains("4 a"));
        assert!(attempt("x*x*x*x >= 17", facts).is_none());
    }

    #[test]
    fn no_sign_from_a_negative_or_missing_lower_bound() {
        let facts = "a: x >= 0\n    b: y >= 0\n    c: z >= 0";
        let lines = attempt("x*y*z >= 0", facts).unwrap();
        assert_eq!(lines.len(), 2);
        assert!(attempt("x*y*z >= 0", &facts.replace("x >= 0", "x >= -1")).is_none());
        assert!(attempt("x*y*w >= 0", facts).is_none());
        assert!(attempt("x*y*z = 0", facts).is_none());
    }
}
