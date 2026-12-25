//! R-STEPS-28. [CruzFilipeEtAl2017] Cruz-Filipe et al., Efficient
//! Certified RAT Verification, §2. One reverse unit propagation check
//! per denied clause. Steps additionally requires a finite proof using
//! the cited occurrence. No solver or mutable proof tree enters here.
mod cnf;
mod cover;
pub(crate) use cover::{ArmEvidence, Coverage, coverage};
mod fold;
mod force;
mod parts;
mod prefix;
pub(crate) use prefix::{Input, Prefixes};
pub(crate) mod units;

use crate::syntax::Formula;
use cnf::Compiler;
pub(crate) use cnf::cache::Cache;
use std::collections::{BTreeMap, BTreeSet};

type Lit = usize;
type Clause = Vec<Lit>;
type Cnf = Vec<Clause>;

#[derive(Clone)]
struct Entry {
    clause: Clause,
    // Indices of original cells. A folded assertion needs all its cells.
    sources: Vec<usize>,
    marked: bool,
}

struct Outcome {
    clash: bool,
    marked: bool,
    used: Vec<usize>,
}

pub(crate) struct Budget {
    work: usize,
    clauses: usize,
    slots: usize,
    product_too_large: bool,
    base_trial: usize,
}

impl Default for Budget {
    fn default() -> Self {
        Self {
            work: 262_144,
            clauses: 4096,
            slots: 65_536,
            product_too_large: false,
            base_trial: 4096,
        }
    }
}

impl Budget {
    pub(crate) fn charge(&mut self, n: usize) -> Option<()> {
        self.work = self.work.checked_sub(n)?;
        Some(())
    }

    fn generated(&mut self, width: usize) -> Option<()> {
        self.clauses = self.clauses.checked_sub(1)?;
        self.slots = self.slots.checked_sub(width)?;
        self.charge(1 + width)
    }

    pub(crate) fn spent(&self) -> usize {
        262_144 - self.work
    }
}

// Indices in the input slice, never solver IDs or private Boolean names.
pub(crate) struct Report {
    pub prior: Vec<usize>,
    pub verdict: Verdict,
}

pub(crate) enum Verdict {
    Absent,
    Idle,
    Stalled,
    Proven {
        cited: Vec<usize>,
        partners: Vec<usize>,
    },
}

#[derive(Clone, Default)]
struct Database {
    db: Vec<Entry>,
    base: BTreeMap<Clause, usize>,
    postings: fold::matching::Postings,
    // One origin per loaded formula, including ones with no surviving
    // cells. Omitted oversized rows retain their original index gap.
    inputs: Vec<Option<usize>>,
    // Parallel to the source entries in db. None denotes the supplied
    // named instance, a discharged citation, or a private definition.
    origin: Vec<Option<usize>>,
}

impl Database {
    fn insert(&mut self, cells: Cnf, source: Option<usize>, budget: &mut Budget) -> Option<()> {
        self.inputs.push(source);
        for clause in cells {
            let next = self.db.len();
            let id = *self.base.entry(clause.clone()).or_insert(next);
            if id == next {
                self.postings.insert(&clause, budget)?;
                self.db.push(Entry {
                    clause,
                    sources: vec![id],
                    marked: false,
                });
                self.origin.push(source);
            }
            if source.is_none() {
                self.origin[id] = None;
            }
        }
        Some(())
    }

    fn witnesses(&self, cells: &Cnf) -> Option<Vec<usize>> {
        let mut ids = BTreeSet::new();
        for cell in cells {
            ids.insert(self.origin[*self.base.get(cell)?]?);
        }
        Some(ids.into_iter().collect())
    }

    fn prove_before_fold(&self, cuts: &[Clause], budget: &mut Budget) -> Option<Verdict> {
        // Keep failed trials within a separate allowance shared by all
        // placements of this line. The established fallback keeps its
        // allowance even if a shallow proof could not be selected.
        let limit = budget.work.min(budget.base_trial);
        let mut trial = Budget {
            work: limit,
            ..Budget::default()
        };
        let result = (|| {
            trial.charge(self.db.len())?;
            let marked = self.db.iter().position(|e| e.marked)?;
            self.prove_with(cuts, &mut trial, |db, cut, trial| {
                force::mark_from_seeds(db, cut, marked, trial)
            })
        })();
        let spent = limit - trial.work;
        budget.base_trial -= spent;
        if result.is_some() {
            budget.charge(spent)?;
        }
        result
    }

    // At a conflict we can reverse any path of unit steps toward
    // the citation: the opposite output plus the other inputs proves
    // the opposite of that path's input. Thus some marked closing row
    // exists iff some finite unit proof uses a marked source.
    fn prove(&self, goal: &[Clause], budget: &mut Budget) -> Option<Verdict> {
        self.prove_with(goal, budget, force::force)
    }

    fn prove_with(
        &self,
        goal: &[Clause],
        budget: &mut Budget,
        force: impl Fn(&[Entry], &Clause, &mut Budget) -> Option<Outcome>,
    ) -> Option<Verdict> {
        let mut marked = false;
        let mut used = BTreeSet::new();
        for cut in goal {
            let result = force(&self.db, cut, budget)?;
            if !result.clash {
                return Some(Verdict::Stalled);
            }
            marked |= result.marked;
            for id in result.used {
                budget.charge(self.db[id].sources.len())?;
                used.extend(self.db[id].sources.iter().copied());
            }
        }
        if !marked {
            return Some(Verdict::Idle);
        }
        let mut cited = BTreeSet::new();
        let mut partners = BTreeSet::new();
        for cell in used {
            if let Some(row) = self.origin[cell] {
                if self.db[cell].marked {
                    cited.insert(row);
                } else {
                    partners.insert(row);
                }
            }
        }
        partners.retain(|id| !cited.contains(id));
        Some(Verdict::Proven {
            cited: cited.into_iter().collect(),
            partners: partners.into_iter().collect(),
        })
    }
}

// R-STEPS-30. [SMTLIBCore27] Distribution removes tautological
// clauses. The empty conjunction proves availability, never relevance.
pub(crate) fn true_by_form(formula: &Formula, budget: &mut Budget) -> Option<bool> {
    if let Formula::Or(parts) = formula
        && parts.len() > 2
        && cover::ordered_partition(parts, budget)?
    {
        return Some(true);
    }
    Some(
        Compiler::default()
            .compile(formula, true, budget)?
            .is_empty(),
    )
}

// The caller has already checked scope, types, binders and arguments.
// A supplied reason is independently justified. An ordinary local
// citation must be available in its entirety before marking any input.
pub(crate) fn check<'a>(
    input: Input<'_, 'a>,
    discharged: &[&Formula<'a>],
    goal: &Formula<'a>,
    reason: &Formula<'a>,
    supplied: bool,
    budget: &mut Budget,
) -> Option<Report> {
    let rows = input.rows;
    if let Some(verdict) = identity(rows, goal, reason, supplied) {
        return Some(Report {
            prior: vec![],
            verdict,
        });
    }
    let (mut compiler, mut data, mut formulas) = input.load(budget)?;
    let incomplete = formulas.len() != rows.len();
    let cuts = compiler.compile(goal, true, budget)?;
    let cells = compiler.compile(reason, true, budget)?;
    let prior = if cuts.is_empty() {
        rows.iter()
            .position(|f| f.same_key(goal))
            .into_iter()
            .collect()
    } else {
        data.witnesses(&cuts).unwrap_or_default()
    };

    if supplied {
        data.insert(cells.clone(), None, budget)?;
        formulas.push(reason);
    }
    let intrinsic = cells.is_empty();
    let verdict = if intrinsic && goal.same_key(reason) {
        Verdict::direct(vec![])
    } else if !intrinsic && let Some(done) = data.mark(&cells, &cuts) {
        done
    } else {
        if !intrinsic {
            for (id, row) in discharged.iter().enumerate() {
                data.insert(
                    compiler.compile(row, true, budget)?,
                    Some(rows.len() + id),
                    budget,
                )?;
                formulas.push(row);
            }
        }
        if !intrinsic
            && !cuts.is_empty()
            && let Some(done) = data.prove_before_fold(&cuts, budget)
        {
            return Some(Report {
                prior,
                verdict: done,
            });
        }
        fold::extend(&formulas, &mut data, &mut compiler, budget)?;
        // R-STEPS-31. Refine the same database lazily. Once each
        // cut closes and one closure cites the reason, extra labels
        // cannot invalidate that proof and need not consume its budget.
        if !intrinsic
            && !cuts.is_empty()
            && let done @ Verdict::Proven { .. } = data.prove(&cuts, budget)?
        {
            done
        } else {
            parts::Graph::new(&mut data, &compiler, budget)?.install(
                &formulas,
                goal,
                reason,
                rows.len(),
                supplied,
                intrinsic,
            )?;
            if cuts.is_empty() {
                // No distributed obligations. Test participation under the
                // whole written denial, which the graph already contains.
                match data.prove(&[vec![]], budget)? {
                    Verdict::Stalled => Verdict::Idle,
                    result => result,
                }
            } else {
                data.prove(&cuts, budget)?
            }
        }
    };
    // Weakening permits a successful proof from fewer inputs.
    // An incomplete prefix can never justify a refusal.
    if incomplete && !matches!(verdict, Verdict::Proven { .. }) {
        return None;
    }
    Some(Report { prior, verdict })
}

fn identity(
    rows: &[&Formula],
    goal: &Formula,
    reason: &Formula,
    supplied: bool,
) -> Option<Verdict> {
    // A denied copy closes without distribution, even when the
    // common formula would have exponentially many clauses.
    if !goal.same_key(reason) {
        return None;
    }
    let cited = if supplied {
        vec![]
    } else {
        vec![rows.iter().position(|f| f.same_key(goal))?]
    };
    Some(Verdict::direct(cited))
}

impl Verdict {
    fn direct(cited: Vec<usize>) -> Self {
        Self::Proven {
            cited,
            partners: vec![],
        }
    }
}

impl Database {
    // R-STEPS-28. Skip a whole oversized premise only on preflight
    // failure. Never use a partial product. All costs already incurred
    // stay charged. Keep original indices despite the omission.
    fn weight(&self) -> usize {
        self.db.iter().map(|entry| 3 * entry.clause.len() + 3).sum()
    }

    fn load_from<'p, 'a>(
        &mut self,
        rows: &[&'p Formula<'a>],
        start: usize,
        compiler: &mut Compiler<'a>,
        budget: &mut Budget,
    ) -> Option<Vec<&'p Formula<'a>>> {
        let mut formulas = Vec::new();
        for (id, &row) in rows.iter().enumerate().skip(start) {
            match compiler.distribute(row, true, budget) {
                Some(cells) => {
                    self.insert(cells, Some(id), budget)?;
                    formulas.push(row);
                }
                None if budget.product_too_large => budget.product_too_large = false,
                None => return None,
            }
        }
        Some(formulas)
    }

    // Check availability before marking. A denied clause already
    // present among the marks clashes without any propagation.
    fn mark(&mut self, cells: &Cnf, cuts: &Cnf) -> Option<Verdict> {
        if cells.iter().any(|c| !self.base.contains_key(c)) {
            return Some(Verdict::Absent);
        }
        for cell in cells {
            self.db[self.base[cell]].marked = true;
        }
        if !cuts.is_empty()
            && cuts
                .iter()
                .all(|c| self.base.get(c).is_some_and(|&i| self.db[i].marked))
        {
            return Some(Verdict::direct(self.witnesses(cuts).unwrap_or_default()));
        }
        None
    }
}

// R-STEPS-33. A bounded, display-only test. No marked sources, ambient
// premises, current goals or previously derived arm rows enter the database.
pub(crate) fn trivial<'a>(
    guards: &[&Formula<'a>],
    row: &Formula<'a>,
    budget: &mut Budget,
) -> Option<bool> {
    let mut compiler = Compiler::default();
    let mut data = Database::default();
    if data.load_from(guards, 0, &mut compiler, budget)?.len() != guards.len() {
        return None;
    }
    let cuts = compiler.compile(row, true, budget)?;
    Some(matches!(data.prove(&cuts, budget)?, Verdict::Idle))
}
