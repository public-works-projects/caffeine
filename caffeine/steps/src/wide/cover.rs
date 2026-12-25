//! R-STEPS-29. The author supplies the alternatives. Check their union
//! by reverse unit propagation [CruzFilipeEtAl2016] §2, then require
//! every conditional in full. Never guess an additional case split.
use super::*;

// A tautological conditional has no cells. It still needs a real
// subproof for cover, but is not a missing logical consequence.
pub(crate) enum ArmEvidence {
    ByForm,
    Missing,
    Rows(Vec<usize>),
}

pub(crate) enum Coverage {
    Unproved,
    Exhaustive {
        cited: Vec<usize>,
        arms: Vec<ArmEvidence>,
    },
}

// Split A_0 first, then split A_1 under not A_0, and so on.
// A final branch containing every failed test completes the cover.
pub(super) fn ordered_partition(parts: &[Formula], budget: &mut Budget) -> Option<bool> {
    let mut tests = vec![];
    for (i, path) in parts.iter().enumerate() {
        let guards = match path {
            Formula::And(guards) => guards.as_slice(),
            _ => std::slice::from_ref(path),
        };
        let last = i + 1 == parts.len();
        if guards.len() != tests.len() + usize::from(!last) {
            return Some(false);
        }
        for (guard, test) in guards.iter().zip(&tests) {
            budget.charge(1 + guard.to_string().len())?;
            if !matches!(guard, Formula::Not(f) if f.as_ref() == *test) {
                return Some(false);
            }
        }
        if !last {
            tests.push(guards.last()?);
        }
    }
    Some(true)
}

pub(crate) fn coverage<'a>(
    rows: &[&Formula<'a>],
    split: &Formula<'a>,
    goal: &Formula<'a>,
    supplied: bool,
    budget: &mut Budget,
) -> Option<Coverage> {
    let Formula::Or(parts) = split else {
        return Some(Coverage::Unproved);
    };
    let mut compiler = Compiler::default();
    let mut data = Database::default();
    let formulas = data.load(rows, &mut compiler, budget)?;
    // Unlike ordinary forcing, a missing arm is a negative answer.
    // Do not diagnose against a database that omitted a premise.
    if formulas.len() != rows.len() {
        return None;
    }
    let cited = if supplied {
        vec![]
    } else {
        let cuts = compiler.compile(split, true, budget)?;
        if let Some(ids) = data.witnesses(&cuts) {
            ids
        } else {
            fold::extend(&formulas, &data.base, &mut compiler, &mut data.db, budget)?;
            let Some(ids) = data.exhaustion(&cuts, budget)? else {
                return Some(Coverage::Unproved);
            };
            ids
        }
    };

    // Match only original cells, never temporary definitions, denials,
    // other arms, nor the result of the exhaustiveness check itself.
    let claim = compiler.compile(goal, true, budget)?;
    let mut arms = Vec::new();
    for part in parts {
        let negative = compiler.compile(part, false, budget)?;
        let needed = cnf::disjunction([&negative, &claim], budget)?;
        arms.push(if needed.is_empty() {
            ArmEvidence::ByForm
        } else {
            data.witnesses(&needed)
                .map_or(ArmEvidence::Missing, ArmEvidence::Rows)
        });
    }
    Some(Coverage::Exhaustive { cited, arms })
}

impl Database {
    // A prior unrelated clash cannot certify a missing disjunction.
    // Require a proof using a temporary denial on every cut. Each
    // temporary row is private, marked, and has no source witnesses.
    fn exhaustion(&mut self, cuts: &Cnf, budget: &mut Budget) -> Option<Option<Vec<usize>>> {
        let mut cited = BTreeSet::new();
        for cut in cuts {
            let start = self.db.len();
            for &lit in cut {
                budget.generated(1)?;
                self.db.push(Entry {
                    clause: vec![lit ^ 1],
                    sources: vec![],
                    marked: true,
                });
            }
            let outcome = force::force(&self.db, &vec![], budget)?;
            self.db.truncate(start);
            if !outcome.marked {
                return Some(None);
            }
            for id in outcome.used.into_iter().filter(|&i| i < start) {
                budget.charge(self.db[id].sources.len())?;
                for &source in &self.db[id].sources {
                    cited.insert(self.origin[source]?);
                }
            }
        }
        Some(Some(cited.into_iter().collect()))
    }
}
