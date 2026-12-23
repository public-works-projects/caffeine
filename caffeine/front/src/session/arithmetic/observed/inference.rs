//! R-ARITH-03. The solver identifies a possible intermediate fact.
//! Only the resulting source lin and round steps can discharge the goal.
use super::super::{Names, Weights, linear_line, search, source::rendered};
use super::{
    BigInt, Obligation, Polynomial, Proof, Row, SourceRow, Value, as_row, bind, combine, decode,
    match_source,
};

pub(in crate::session::arithmetic) fn inferences(
    goal: &Obligation,
    sources: &[SourceRow],
    origins: &[String],
    events: &[String],
    accept: &mut impl FnMut(&[String]) -> bool,
) -> Option<(Proof, Option<usize>)> {
    let mut attempts = 12;
    for (index, text) in events
        .iter()
        .enumerate()
        .filter_map(|(i, e)| Some((i, e.strip_prefix("arithmetic ")?)))
        .filter(|(_, raw)| !raw.starts_with(r#"{"kind":"linear_conflict","#))
        .take(16)
    {
        if text.len() > 256 * 1024 {
            continue;
        }
        let Ok(data) = serde_json::from_str::<Value>(text) else {
            continue;
        };
        if let Some(lines) = recover(goal, sources, origins, &data, &mut attempts)
            && accept(&lines)
        {
            return Some((lines, Some(index)));
        }
    }
    None
}

struct Inputs<'a> {
    goal: &'a Obligation,
    sources: &'a [SourceRow],
    origins: &'a [String],
    terms: &'a [Value],
    rows: &'a [Value],
}

fn recover(
    goal: &Obligation,
    sources: &[SourceRow],
    origins: &[String],
    data: &Value,
    attempts: &mut usize,
) -> Option<Proof> {
    let conclusion = data.get("conclusion")?;
    conclusion.get("atom")?;
    let inputs = Inputs {
        goal,
        sources,
        origins,
        terms: data["terms"].as_array()?,
        rows: data["rows"].as_array()?,
    };
    if !(1..=24).contains(&inputs.rows.len()) {
        return None;
    }
    let target = decode(goal, inputs.terms, conclusion)?;
    if target.equality || target.poly.is_constant() {
        return None;
    }
    let mut names = Names { goal, next: 0 };
    let direct = as_row(goal, &goal.goal).as_ref() == Some(&target);
    let text = if direct {
        rendered(goal, &goal.goal)?
    } else {
        target.poly.display(false)
    };
    let mut proof = vec![];
    let label = match data["kind"].as_str()? {
        "derived_bound" => {
            let weights = inputs.bound(&target)?;
            let label = names.fresh();
            proof.push(linear_line(&label, &text, &weights));
            label
        }
        "integer_cut" => {
            let (premise, divisor) = inputs.cut(&target, &mut names, &mut proof, attempts)?;
            let label = names.fresh();
            proof.push(format!(
                "arith {label}: {text} by round {premise} {divisor}"
            ));
            label
        }
        _ => return None,
    };
    if !direct {
        *attempts = attempts.checked_sub(1)?;
        proof.push(search::with_bound(
            sources,
            &label,
            target.poly,
            &names.fresh(),
        )?);
    }
    Some(proof)
}

impl Inputs<'_> {
    fn bound(&self, target: &Row) -> Option<Weights> {
        let weighted = self
            .rows
            .iter()
            .map(|row| {
                let entry = bind(self.goal, self.sources, self.origins, self.terms, row)?;
                (entry.0.name != "@goal").then_some(entry)
            })
            .collect::<Option<Vec<_>>>()?;
        let (weights, sum) = combine(weighted)?;
        let mut residual = target.poly.clone();
        residual.add_scaled(&sum.poly, &(-1).into())?;
        (!weights.is_empty() && residual.is_constant() && residual.offset() >= BigInt::ZERO)
            .then_some(weights)
    }

    fn support(&self) -> Option<Vec<SourceRow>> {
        self.rows
            .iter()
            .map(|record| {
                // Unit weights on support sets would invent a derivation.
                if record.get("coefficient").is_some() {
                    return None;
                }
                let mut row = decode(self.goal, self.terms, record)?;
                let (source, _) =
                    match_source(self.sources, self.origins, record, &row).or_else(|| {
                        // The SAT core can use one direction of a source
                        // equality. Require the same zero set and the same
                        // origin restriction. Never promote an inequality.
                        if row.equality {
                            return None;
                        }
                        row.equality = true;
                        match_source(self.sources, self.origins, record, &row)
                    })?;
                (source.name != "@goal").then(|| source.clone())
            })
            .collect()
    }

    fn cut(
        &self,
        target: &Row,
        names: &mut Names<'_>,
        proof: &mut Proof,
        attempts: &mut usize,
    ) -> Option<(String, BigInt)> {
        if target.poly.0.keys().any(|key| key.len() > 1) {
            return None;
        }
        let support = self.support()?;
        for source in &support {
            if let Some((rounded, d)) = source.row.poly.round()
                && rounded == target.poly
            {
                return Some((source.name.clone(), d));
            }
        }
        // [RocqMicromega91] Micromega, “Cutting plane proofs”. A source
        // combination d*T + d-1 >= 0 rounds exactly to T >= 0 for integer T.
        for d in 2..=5 {
            *attempts = attempts.checked_sub(1)?;
            let Some(poly) = lift(&target.poly, d) else {
                continue;
            };
            let row = Row {
                poly: poly.clone(),
                equality: false,
            };
            if let Some(weights) = search::prove_bound(&support, row) {
                let label = names.fresh();
                proof.push(linear_line(&label, &poly.display(false), &weights));
                return Some((label, d.into()));
            }
        }
        None
    }
}

fn lift(target: &Polynomial, d: i32) -> Option<Polynomial> {
    let mut poly = target.scale(&d.into())?;
    poly.add_term(vec![], (d - 1).into())?;
    Some(poly)
}
