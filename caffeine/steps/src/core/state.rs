//! R-STEPS-28. [CruzFilipeEtAl2017] §2, unit propagation. Every forced
//! literal keeps the outermost place on one path at which it is forced.
//! The queue works outwards first, so the first clash gives the place.
//! A mark follows what is forced from the citation. A letter put together
//! from its own parts is never taken apart again. That keeps the marks of
//! an idle citation away from the claim.
use super::letters::{Letters, Lit, Owner, TRUE};
use super::{Exhausted, RowId};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};

pub(super) type Level = usize;
pub(super) const NEVER: Level = usize::MAX;

/// Whether a literal was given, or only composed from its own parts.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum Slot {
    Given = 0,
    Built = 1,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum Why {
    Truth,
    Row(RowId),
    Denied,
    Cited,
    Clause(usize),
    Marked {
        clause: usize,
        premise: Lit,
        slot: Slot,
    },
}

/// A part that some row states here. A shown implication is a weaker
/// source than the line that states the same.
#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct Known {
    pub level: Level,
    pub shown: bool,
    // Not a place on this path, but one whose suppositions all hold here.
    pub foreign: bool,
    pub row: RowId,
    pub place: usize,
}

#[derive(Clone, Copy)]
pub(super) struct Cell {
    pub level: Level,
    pub why: Why,
}

pub(super) const EMPTY: Cell = Cell {
    level: NEVER,
    why: Why::Truth,
};

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
enum Kind {
    Plain(Slot),
    Mark(Slot),
}

// Level, then the denial, then arrival.
type Event = Reverse<(Level, bool, usize, Lit, Kind, Why)>;

#[derive(Clone)]
pub(super) enum Undo {
    Forced(Lit, Cell),
    Given(Lit, Level),
    Mark(Lit, Slot, Cell),
}

// The two largest levels among the other members of a clause.
#[derive(Clone, Copy)]
pub(super) struct Peak {
    first: Level,
    at: usize,
    second: Level,
}

#[derive(Clone, Copy)]
pub(super) struct Clash {
    pub level: Level,
    pub lit: Lit,
    pub slot: Slot,
}

/// Give up on places at or beyond the answers already known.
#[derive(Clone, Copy)]
pub(super) struct Stop {
    pub cap: Level,
    pub known: Level,
    pub floor: Level,
}

#[derive(Clone, Default)]
pub(super) struct State {
    pub path: Vec<usize>,
    pub forced: Vec<Cell>,
    pub(super) given: Vec<Level>,
    pub(super) marks: Vec<[Cell; 2]>,
    pub(super) lost: Vec<usize>,
    pub(super) peaks: Vec<Option<Peak>>,
    pub clash: Option<Clash>,
    pub marked_clash: Option<Clash>,
    pub(super) log: Vec<Undo>,
    pub trial: bool,
    pub definitions_only: bool,
    pub(super) marking: bool,
    queue: BinaryHeap<Event>,
    arrivals: usize,
    // Written parts that can be cited here, with their row.
    pub rows: BTreeMap<Lit, Known>,
    pub seen_rows: usize,
    // Where each place's suppositions all hold on this path.
    pub levels: Vec<Level>,
}

type Outcome = Result<(), Exhausted>;

impl State {
    pub fn level(&self, lit: Lit) -> Level {
        self.forced.get(lit.index()).map_or(NEVER, |c| c.level)
    }

    pub fn mark_of(&self, lit: Lit, slot: Slot) -> Cell {
        self.marks[lit.index()][slot as usize]
    }

    /// Include letters and clauses written since the last use.
    pub fn catch_up(&mut self, db: &Letters, work: &mut usize) -> Outcome {
        self.make_room(db);
        if self.forced[TRUE.index()].level == NEVER {
            self.put(TRUE, 0, Why::Truth, Slot::Given);
        }
        for id in self.lost.len()..db.clauses.len() {
            let lits = &db.clauses[id].lits;
            spend(work, lits.len())?;
            let lost = lits.iter().filter(|&&l| self.level(!l) < NEVER).count();
            self.lost.push(lost);
            self.peaks.push(None);
            if lost + 1 >= lits.len() {
                self.fire(db, id, work)?;
            }
        }
        self.run(db, None, work)
    }

    /// A scratch state looks only at the definitions it meets.
    pub fn scratch(db: &Letters, work: &mut usize) -> Result<Self, Exhausted> {
        let mut state = Self {
            definitions_only: true,
            ..Self::default()
        };
        spend(work, 1 + db.clauses.len() / 64)?;
        state.make_room(db);
        state.lost = vec![0; db.clauses.len()];
        state.peaks = vec![None; db.clauses.len()];
        state.put(TRUE, 0, Why::Truth, Slot::Given);
        state.run(db, None, work)?;
        Ok(state)
    }

    fn make_room(&mut self, db: &Letters) {
        let size = db.falsifies.len();
        self.forced.resize(size, EMPTY);
        self.given.resize(size, NEVER);
        self.marks.resize(size, [EMPTY; 2]);
    }

    fn arrive(&mut self, lit: Lit, level: Level, why: Why, kind: Kind) {
        self.arrivals += 1;
        let later = why != Why::Denied;
        self.queue
            .push(Reverse((level, later, self.arrivals, lit, kind, why)));
    }

    pub fn put(&mut self, lit: Lit, level: Level, why: Why, slot: Slot) {
        let known = self.forced[lit.index()].level <= level
            && (slot == Slot::Built || self.given[lit.index()] <= level);
        if !known {
            self.arrive(lit, level, why, Kind::Plain(slot));
        }
    }

    pub fn mark(&mut self, lit: Lit, level: Level, why: Why, slot: Slot) {
        self.marking = true;
        if self.mark_of(lit, slot).level > level {
            self.arrive(lit, level, why, Kind::Mark(slot));
        }
    }

    // A definition may use its own letter only as given, never as built.
    fn premise(&self, db: &Letters, clause: usize, lit: Lit) -> Level {
        if db.clauses[clause].owns(lit) {
            self.given[(!lit).index()]
        } else {
            self.forced[(!lit).index()].level
        }
    }

    fn peak(&mut self, db: &Letters, id: usize, work: &mut usize) -> Result<Peak, Exhausted> {
        if let Some(peak) = self.peaks[id] {
            return Ok(peak);
        }
        let lits = &db.clauses[id].lits;
        spend(work, lits.len())?;
        let mut peak = Peak {
            first: 0,
            at: usize::MAX,
            second: 0,
        };
        for (at, &lit) in lits.iter().enumerate() {
            let level = self.premise(db, id, lit);
            if peak.at == usize::MAX || level > peak.first {
                peak.second = peak.first;
                peak.first = level;
                peak.at = at;
            } else {
                peak.second = peak.second.max(level);
            }
        }
        self.peaks[id] = Some(peak);
        Ok(peak)
    }

    // The members that can follow, each with its place.
    fn targets(peak: Peak, lits: &[Lit]) -> impl Iterator<Item = (usize, Lit, Level)> {
        let single = peak.first == NEVER;
        let (start, end) = if single {
            (peak.at, peak.at + 1)
        } else {
            (0, lits.len())
        };
        (start..end)
            .map(move |at| {
                let level = if at == peak.at {
                    peak.second
                } else {
                    peak.first
                };
                (at, lits[at], level)
            })
            .filter(|t| t.2 < NEVER)
    }

    fn fire(&mut self, db: &Letters, id: usize, work: &mut usize) -> Outcome {
        let clause = &db.clauses[id];
        if self.definitions_only && !matches!(clause.owner, Owner::Letter(_)) {
            return Ok(());
        }
        let peak = self.peak(db, id, work)?;
        for (_, lit, level) in Self::targets(peak, &clause.lits) {
            let slot = if clause.owns(lit) {
                Slot::Built
            } else {
                Slot::Given
            };
            self.put(lit, level, Why::Clause(id), slot);
        }
        if self.marking {
            spend(work, clause.lits.len())?;
            for &lit in &clause.lits {
                for slot in [Slot::Given, Slot::Built] {
                    let level = self.mark_of(!lit, slot).level;
                    if level < NEVER {
                        self.carry(db, id, !lit, slot, level, work)?;
                    }
                }
            }
        }
        Ok(())
    }

    // Move one mark through one clause.
    fn carry(
        &mut self,
        db: &Letters,
        id: usize,
        premise: Lit,
        slot: Slot,
        marked: Level,
        work: &mut usize,
    ) -> Outcome {
        let clause = &db.clauses[id];
        if (clause.owns(premise) && slot == Slot::Built)
            || (self.definitions_only && !matches!(clause.owner, Owner::Letter(_)))
        {
            return Ok(());
        }
        let peak = self.peak(db, id, work)?;
        spend(work, 1)?;
        for (_, lit, level) in Self::targets(peak, &clause.lits) {
            if lit == !premise {
                continue;
            }
            let built = if clause.owns(lit) {
                Slot::Built
            } else {
                Slot::Given
            };
            let why = Why::Marked {
                clause: id,
                premise,
                slot,
            };
            self.mark(lit, level.max(marked), why, built);
        }
        Ok(())
    }

    pub(super) fn settled(&self) -> bool {
        self.queue.is_empty()
    }

    fn limit(&self, stop: Stop) -> Level {
        let plain = self.clash.map_or(NEVER, |c| c.level);
        let marked = self.marked_clash.map_or(NEVER, |c| c.level);
        plain
            .max(marked.min(stop.known))
            .max(stop.floor)
            .min(stop.cap)
    }

    pub fn run(&mut self, db: &Letters, stop: Option<Stop>, work: &mut usize) -> Outcome {
        while let Some(Reverse((level, _, _, lit, kind, why))) = self.queue.pop() {
            if stop.is_some_and(|stop| level >= self.limit(stop)) {
                self.queue.clear();
                break;
            }
            spend(work, 1)?;
            match kind {
                Kind::Plain(slot) => self.force(db, lit, Cell { level, why }, slot, work)?,
                Kind::Mark(slot) => self.spread(db, lit, Cell { level, why }, slot, work)?,
            }
        }
        Ok(())
    }

    fn meet(&mut self, level: Level, lit: Lit, slot: Slot) {
        if level < self.marked_clash.map_or(NEVER, |c| c.level) {
            self.marked_clash = Some(Clash { level, lit, slot });
        }
    }

    // A built letter only contradicts the opposite if that was given.
    fn meet_marks(&mut self, lit: Lit, level: Level, slot: Slot) {
        if self.marking {
            let mark = self.mark_of(!lit, slot).level;
            if mark < NEVER {
                self.meet(level.max(mark), !lit, slot);
            }
        }
    }

    fn force(
        &mut self,
        db: &Letters,
        lit: Lit,
        cell: Cell,
        slot: Slot,
        work: &mut usize,
    ) -> Outcome {
        let level = cell.level;
        let given = slot == Slot::Given && self.given[lit.index()] > level;
        if given {
            self.note(Undo::Given(lit, self.given[lit.index()]));
            self.given[lit.index()] = level;
            self.meet_marks(lit, level, Slot::Built);
        }
        let old = self.forced[lit.index()];
        let improved = old.level > level;
        if improved {
            self.note(Undo::Forced(lit, old));
            self.forced[lit.index()] = cell;
            self.contradict(lit);
            self.meet_marks(lit, level, Slot::Given);
        }
        if !given && !improved {
            return Ok(());
        }
        spend(work, db.falsifies[lit.index()].len())?;
        for &id in &db.falsifies[lit.index()] {
            if improved && old.level == NEVER {
                self.lost[id] += 1;
            }
            // The clauses defining this letter read only its given level.
            let touched = if db.clauses[id].owns(lit) {
                given
            } else {
                improved
            };
            if touched {
                self.peaks[id] = None;
                if self.lost[id] + 1 >= db.clauses[id].lits.len() {
                    self.fire(db, id, work)?;
                }
            }
        }
        Ok(())
    }

    fn spread(
        &mut self,
        db: &Letters,
        lit: Lit,
        cell: Cell,
        slot: Slot,
        work: &mut usize,
    ) -> Outcome {
        let old = self.mark_of(lit, slot);
        if old.level <= cell.level {
            return Ok(());
        }
        self.note(Undo::Mark(lit, slot, old));
        self.marks[lit.index()][slot as usize] = cell;
        let opposite = match slot {
            Slot::Given => self.level(!lit),
            Slot::Built => self.given[(!lit).index()],
        };
        if opposite < NEVER {
            self.meet(cell.level.max(opposite), lit, slot);
        }
        // The plain letter can arrive later. It then carries the mark.
        if self.level(lit) == NEVER {
            return Ok(());
        }
        spend(work, db.falsifies[lit.index()].len())?;
        for &id in &db.falsifies[lit.index()] {
            if self.lost[id] + 1 >= db.clauses[id].lits.len() {
                self.carry(db, id, lit, slot, cell.level, work)?;
            }
        }
        Ok(())
    }
}

pub(super) fn spend(work: &mut usize, amount: usize) -> Outcome {
    *work = work.checked_sub(amount).ok_or(Exhausted)?;
    Ok(())
}
