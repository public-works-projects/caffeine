//! R-STEPS-28. [CruzFilipeEtAl2017] §2. Deny one part of the claim and
//! force outwards first. A clash reached by the citation's mark proves the
//! line. The claim's own remaining alternatives are cut only if plain
//! forcing has not settled the question. Nothing else is ever guessed.
use super::letters::{Letters, Lit, Owner, Shape, TRUE};
use super::state::{Clash, Level, NEVER, Slot, State, Stop, Why, spend};
use super::{Exhausted, RowId, Usable};
use std::collections::BTreeSet;

/// The inputs of one clash.
#[derive(Clone, Debug, Default)]
pub(super) struct Evidence {
    pub rows: BTreeSet<RowId>,
    pub cited: BTreeSet<RowId>,
}

impl Evidence {
    pub fn include(&mut self, other: &Self) {
        self.rows.extend(&other.rows);
        self.cited.extend(&other.cited);
    }
}

/// A place where the citation can be used, with the row that supplies it.
#[derive(Clone, Copy)]
pub(super) struct Seed {
    pub lit: Lit,
    pub level: Level,
    pub row: Option<RowId>,
}

pub(super) struct Question<'p> {
    pub seeds: &'p [Seed],
    pub floor: Level,
    /// Check that a clash takes part in the denial itself.
    pub mark_denial: bool,
    pub usable: Usable<'p>,
}

struct Found {
    plain: Level,
    marked: Level,
    plain_evidence: Evidence,
    marked_evidence: Evidence,
}

impl Found {
    fn evidence(&self, level: Level) -> &Evidence {
        if self.marked <= level {
            &self.marked_evidence
        } else {
            &self.plain_evidence
        }
    }
}

pub(super) struct Proof {
    pub plain: Level,
    pub level: Level,
    pub evidence: Evidence,
}

// One claim can need a product of cuts. The limit is explicit.
const CUTS: usize = 256;

#[derive(Clone, Copy)]
struct Limits {
    cap: Level,
    known: Level,
}

/// One claim against one forced state.
pub(super) struct Trial<'t, 'q> {
    pub state: &'t mut State,
    pub ask: &'t Question<'q>,
    pub work: &'t mut usize,
    allowance: usize,
}

impl<'t, 'q> Trial<'t, 'q> {
    pub fn new(state: &'t mut State, ask: &'t Question<'q>, work: &'t mut usize) -> Self {
        Self {
            state,
            ask,
            work,
            allowance: CUTS,
        }
    }

    pub fn prove(mut self, db: &mut Letters, claim: Lit) -> Result<Proof, Exhausted> {
        let mut cuts = vec![];
        for part in db.parts(claim) {
            match db.directions(part) {
                Some(both) => cuts.extend(both),
                None => cuts.push(part),
            }
        }
        self.state.catch_up(db, self.work)?;
        let mut plain = 0;
        let mut marked = NEVER;
        let mut found = vec![];
        for cut in cuts {
            let mut splits = vec![];
            alternatives(db, !cut, &mut splits);
            let denial = self.ask.mark_denial;
            let limits = Limits {
                cap: NEVER,
                known: if denial { NEVER } else { marked },
            };
            let one = self.sweep(db, &[!cut], &splits, limits)?;
            plain = plain.max(if denial { one.marked } else { one.plain });
            marked = marked.min(one.marked);
            if plain == NEVER {
                return Ok(Proof {
                    plain,
                    level: NEVER,
                    evidence: Evidence::default(),
                });
            }
            found.push(one);
        }
        let level = plain.max(marked);
        let mut evidence = Evidence::default();
        for one in &found {
            evidence.include(one.evidence(level));
        }
        Ok(Proof {
            plain,
            level,
            evidence,
        })
    }

    fn sweep(
        &mut self,
        db: &Letters,
        denied: &[Lit],
        splits: &[Lit],
        limits: Limits,
    ) -> Result<Found, Exhausted> {
        self.allowance = self.allowance.checked_sub(1).ok_or(Exhausted)?;
        let start = self.state.logged();
        let outer = (self.state.trial, self.state.clash, self.state.marked_clash);
        let floor = self.ask.floor;
        self.state.trial = true;
        self.assert(denied);
        let stop = Stop {
            cap: limits.cap,
            known: limits.known,
            floor,
        };
        self.state.run(db, Some(stop), self.work)?;
        let mut found = self.outcome(db)?;
        let bound = found.plain.max(floor);
        if bound > floor {
            self.split(db, splits, bound, limits, &mut found)?;
        }
        self.state.undo_to(db, start);
        (self.state.trial, self.state.clash, self.state.marked_clash) = outer;
        if !self.state.trial {
            self.state.end_marks();
        }
        Ok(found)
    }

    fn assert(&mut self, denied: &[Lit]) {
        let floor = self.ask.floor;
        for seed in self.ask.seeds {
            let why = seed.row.map_or(Why::Cited, Why::Row);
            self.state.put(seed.lit, seed.level, why, Slot::Given);
            self.state.mark(seed.lit, seed.level, why, Slot::Given);
        }
        for &lit in denied {
            self.state.put(lit, floor, Why::Denied, Slot::Given);
            if self.ask.mark_denial {
                self.state.mark(lit, floor, Why::Denied, Slot::Given);
            }
        }
    }

    fn outcome(&mut self, db: &Letters) -> Result<Found, Exhausted> {
        let marked = self.state.marked_clash.map_or(NEVER, |c| c.level);
        let plain = self.state.clash.map_or(NEVER, |c| c.level).min(marked);
        let marked_evidence = match self.state.marked_clash {
            Some(clash) => self.trace(db, clash, Some(clash.slot))?,
            None => Evidence::default(),
        };
        let plain_evidence = match self.state.clash {
            Some(clash) if clash.level <= plain => self.trace(db, clash, None)?,
            _ => marked_evidence.clone(),
        };
        Ok(Found {
            plain,
            marked,
            plain_evidence,
            marked_evidence,
        })
    }

    // Try each alternative of one remaining side of the denied claim. All
    // must clash further out than the answer known so far.
    fn split(
        &mut self,
        db: &Letters,
        splits: &[Lit],
        bound: Level,
        limits: Limits,
        found: &mut Found,
    ) -> Result<(), Exhausted> {
        let settled = |b: &Vec<Lit>| b.iter().all(|&l| self.state.level(l) < bound);
        let mut open = splits.to_vec();
        open.retain(|&side| !branches(db, side).iter().any(settled));
        let Some((&side, rest)) = open.split_first() else {
            return Ok(());
        };
        let mut results = vec![];
        for branch in branches(db, side) {
            let mut next = rest.to_vec();
            for &lit in &branch {
                alternatives(db, lit, &mut next);
            }
            let limits = Limits {
                cap: bound,
                ..limits
            };
            let one = self.sweep(db, &branch, &next, limits)?;
            if one.plain >= bound {
                return Ok(());
            }
            results.push(one);
        }
        found.join(&results);
        Ok(())
    }
}

impl Found {
    fn join(&mut self, results: &[Self]) {
        self.plain = results.iter().map(|r| r.plain).max().unwrap_or(0);
        self.plain_evidence = Evidence::default();
        for one in results {
            self.plain_evidence.include(&one.plain_evidence);
        }
        let marked = results.iter().map(|r| r.marked).min().unwrap_or(NEVER);
        let level = self.plain.max(marked);
        if level < self.marked {
            self.marked = level;
            self.marked_evidence = Evidence::default();
            for one in results {
                self.marked_evidence.include(one.evidence(level));
            }
        }
    }
}

// A denied group is a choice among its denied members.
fn branches(db: &Letters, side: Lit) -> Vec<Vec<Lit>> {
    match db.shape(side) {
        Shape::And(parts) => parts.iter().map(|&p| vec![!p]).collect(),
        Shape::Iff(left, right) => {
            let right = if side.negative() { !*right } else { *right };
            vec![vec![*left, right], vec![!*left, !right]]
        }
        Shape::Atom => vec![],
    }
}

fn alternatives(db: &Letters, lit: Lit, out: &mut Vec<Lit>) {
    match db.shape(lit) {
        Shape::Atom => {}
        Shape::And(parts) if !lit.negative() => {
            parts.iter().for_each(|&p| alternatives(db, p, out));
        }
        _ if lit != !TRUE => out.push(lit),
        _ => {}
    }
}

type Step = (Lit, Option<Slot>);

impl Trial<'_, '_> {
    /// Collect the rows behind one clash. A row used at another place also
    /// needs whatever established its suppositions here.
    fn trace(
        &mut self,
        db: &Letters,
        clash: Clash,
        slot: Option<Slot>,
    ) -> Result<Evidence, Exhausted> {
        let mut out = Evidence::default();
        let mut seen = BTreeSet::new();
        let mut todo: Vec<Step> = vec![(!clash.lit, None), (clash.lit, slot)];
        while let Some((lit, slot)) = todo.pop() {
            if !seen.insert((lit, slot)) {
                continue;
            }
            spend(self.work, 1)?;
            let why = match slot {
                Some(slot) => self.state.mark_of(lit, slot).why,
                None => self.state.forced[lit.index()].why,
            };
            match why {
                Why::Truth | Why::Denied | Why::Cited => {}
                Why::Row(row) => {
                    out.rows.insert(row);
                    if slot.is_some() {
                        out.cited.insert(row);
                    }
                }
                Why::Clause(id) => {
                    self.premises(db, (id, lit, None, clash.level), &mut out, &mut todo);
                }
                Why::Marked {
                    clause,
                    premise,
                    slot,
                } => {
                    todo.push((premise, Some(slot)));
                    self.premises(
                        db,
                        (clause, lit, Some(premise), clash.level),
                        &mut out,
                        &mut todo,
                    );
                }
            }
        }
        Ok(out)
    }

    fn premises(
        &self,
        db: &Letters,
        (id, target, marked, bound): (usize, Lit, Option<Lit>, Level),
        out: &mut Evidence,
        todo: &mut Vec<Step>,
    ) {
        let clause = &db.clauses[id];
        let mut skip = 0;
        if let Owner::Row { row, place, guards } = clause.owner {
            out.rows.insert(row);
            let level = self.state.levels.get(place).copied().unwrap_or(NEVER);
            if level <= bound {
                let here = self.state.path[level];
                if here == place || (self.ask.usable)(row, here) {
                    skip = guards;
                }
            }
        }
        for (at, &lit) in clause.lits.iter().enumerate() {
            if at >= skip && lit != target && Some(!lit) != marked {
                todo.push((!lit, None));
            }
        }
    }
}
