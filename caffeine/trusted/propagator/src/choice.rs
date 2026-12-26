//! What a proof by cases rests on. Local derivation: a choice is there because
//! something is denied, `(A or B) and C` for one. If each of its branches
//! fails, the denial fails, and not the page. So whoever ends the branches of
//! a choice names that denial in their place. Else a failure would look as if
//! it needed nothing, and the branches beside the denial would be left out.
//! Nothing outside this file can take a denial out of the evidence.
use super::letters::{Letters, Lit, Shape, TRUE};
use std::collections::BTreeSet;

/// The denials that a clash rests on: that of the claim, and branches.
#[derive(Clone, Debug, Default)]
pub(super) struct Denials(BTreeSet<Lit>);

impl Denials {
    pub fn add(&mut self, denied: Lit) {
        self.0.insert(denied);
    }

    pub fn include(&mut self, other: &Self) {
        self.0.extend(&other.0);
    }

    pub fn any_of(&self, branch: &[Lit]) -> bool {
        branch.iter().any(|lit| self.0.contains(lit))
    }
}

/// A group or an iff of which one branch holds, once a literal is denied.
#[derive(Clone, Copy)]
pub(super) struct Choice {
    side: Lit,
    from: Lit,
}

impl Choice {
    /// All choices in what is denied. An atom has none.
    pub fn within(db: &Letters, denied: Lit, out: &mut Vec<Self>) {
        Self::inside(db, denied, denied, out);
    }

    fn inside(db: &Letters, side: Lit, from: Lit, out: &mut Vec<Self>) {
        match db.shape(side) {
            Shape::Atom => {}
            Shape::And(parts) if !side.negative() => {
                for &part in parts {
                    Self::inside(db, part, from, out);
                }
            }
            // `false` has no branch. It is no choice, but a clash.
            _ if side == !TRUE => {}
            _ => out.push(Self { side, from }),
        }
    }

    /// Choices are taken by their form, so the order of writing does not matter.
    pub fn rank(&self, db: &Letters) -> (u64, bool) {
        db.rank(self.side)
    }

    /// A denied group is a choice among its denied members.
    pub fn branches(&self, db: &Letters) -> Vec<Vec<Lit>> {
        match db.shape(self.side) {
            Shape::And(parts) => parts.iter().map(|&part| vec![!part]).collect(),
            Shape::Iff(left, right) => {
                let right = right.signed(self.side.negative());
                vec![vec![*left, right], vec![!*left, !right]]
            }
            Shape::Atom => unreachable!("an atom is no choice"),
        }
    }

    /// Every branch has failed. What one of them rests on is then what gave the
    /// choice, instead of the branch. What was denied before the choice stays.
    pub fn end(&self, branch: &[Lit], outer: &[Lit], rests: &mut Denials) {
        for lit in branch.iter().filter(|lit| !outer.contains(lit)) {
            rests.0.remove(lit);
        }
        rests.0.insert(self.from);
    }
}

/// Only for tests: try every branch, whatever the evidence says.
#[cfg(test)]
pub(super) mod patient {
    use std::cell::Cell;

    thread_local!(static ON: Cell<bool> = const { Cell::new(false) });

    pub fn on() -> bool {
        ON.get()
    }

    pub fn with<T>(run: impl FnOnce() -> T) -> T {
        ON.set(true);
        let answer = run();
        ON.set(false);
        answer
    }
}
