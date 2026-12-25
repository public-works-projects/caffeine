//! Distributed Boolean clauses over the exact typed atoms of the Steps prefix.
//! [SMTLIBCore27], Core 2.7, :definition. The clause view distributes
//! disjunction over conjunction using those Boolean truth functions.
//! The empty conjunction denotes true and its one empty clause denotes false.

use super::*;
use crate::syntax::Atom;

mod atoms;
pub(super) mod cache;
mod clauses;
pub(super) use clauses::disjunction;

#[derive(Clone, Default)]
pub(super) struct Compiler<'a> {
    atoms: atoms::Interner<'a>,
    pub(super) cache: Option<cache::Cache>,
    // Consecutive implications often share a large discharged condition.
    // Only the negative CNF is reused, within this single atom environment.
    antecedent: Option<(Formula<'a>, Cnf)>,
}

const POS: usize = 0;
const NEG: usize = 1;
type Signed = [Cnf; 2];
type Requested = [bool; 2];

impl<'a> Compiler<'a> {
    pub(super) fn compile(
        &mut self,
        formula: &Formula<'a>,
        positive: bool,
        budget: &mut Budget,
    ) -> Option<Cnf> {
        self.memoized(formula, positive, budget)
    }

    // All inputs belong to one checked name environment. Failure leaves
    // the shared budget and interned IDs spent for this attempted line.
    pub(super) fn distribute(
        &mut self,
        formula: &Formula<'a>,
        positive: bool,
        budget: &mut Budget,
    ) -> Option<Cnf> {
        if positive && let Formula::Implies(head, tail) = formula {
            budget.charge(1)?;
            if matches!(&self.antecedent, Some((old, _)) if old == head.as_ref()) {
                budget.charge(head.to_string().len())?;
            } else {
                let [_, negative] = self.signed(head, [false, true], budget)?;
                self.antecedent = Some(((**head).clone(), negative));
            }
            let [conclusion, _] = self.signed(tail, [true, false], budget)?;
            return disjunction([&self.antecedent.as_ref()?.1, &conclusion], budget);
        }
        let [yes, no] = self.signed(formula, [positive, !positive], budget)?;
        Some(if positive { yes } else { no })
    }

    pub(super) fn atoms(&self) -> usize {
        self.atoms.len()
    }

    pub(super) fn atom_id(&self, atom: &Atom<'a>, budget: &mut Budget) -> Option<Lit> {
        self.atoms.find(atom, budget)
    }

    // Retain both demanded signs together. Even when Iff demands both
    // signs of each child, each subtree is traversed once per compilation.
    fn signed(
        &mut self,
        formula: &Formula<'a>,
        want: Requested,
        budget: &mut Budget,
    ) -> Option<Signed> {
        budget.charge(1)?;
        match formula {
            Formula::Atomic(atom) => self.literal(atom, want, budget),
            Formula::False => Some([
                if want[POS] {
                    clauses::falsity(budget)?
                } else {
                    vec![]
                },
                vec![],
            ]),
            Formula::Not(body) => {
                let [yes, no] = self.signed(body, [want[NEG], want[POS]], budget)?;
                Some([no, yes])
            }
            Formula::And(parts) | Formula::Or(parts) => {
                self.group(parts, matches!(formula, Formula::And(_)), want, budget)
            }
            Formula::Implies(a, b) => self.implication(a, b, want, budget),
            Formula::Iff(a, b) => self.biconditional(a, b, want, budget),
        }
    }

    fn literal(&mut self, atom: &Atom<'a>, want: Requested, budget: &mut Budget) -> Option<Signed> {
        let id = self.atoms.intern(atom, budget)?;
        let mut out = [vec![], vec![]];
        for sign in [POS, NEG] {
            if want[sign] {
                budget.generated(1)?;
                out[sign] = vec![vec![id ^ sign]];
            }
        }
        Some(out)
    }

    fn group(
        &mut self,
        parts: &[Formula<'a>],
        conjunction: bool,
        want: Requested,
        budget: &mut Budget,
    ) -> Option<Signed> {
        let mut children: [Vec<Cnf>; 2] = [vec![], vec![]];
        for part in parts {
            let [yes, no] = self.signed(part, want, budget)?;
            for (sign, cnf) in [yes, no].into_iter().enumerate() {
                if want[sign] {
                    budget.charge(1)?;
                    children[sign].push(cnf);
                }
            }
        }
        let [yes, no] = children;
        Some([
            group(conjunction, want[POS], yes, budget)?,
            group(!conjunction, want[NEG], no, budget)?,
        ])
    }

    fn implication(
        &mut self,
        a: &Formula<'a>,
        b: &Formula<'a>,
        want: Requested,
        budget: &mut Budget,
    ) -> Option<Signed> {
        let [a_yes, a_no] = self.signed(a, [want[NEG], want[POS]], budget)?;
        let [b_yes, b_no] = self.signed(b, want, budget)?;
        Some([
            if want[POS] {
                disjunction([&a_no, &b_yes], budget)?
            } else {
                vec![]
            },
            if want[NEG] {
                clauses::conjunction([a_yes, b_no], budget)?
            } else {
                vec![]
            },
        ])
    }

    fn biconditional(
        &mut self,
        a: &Formula<'a>,
        b: &Formula<'a>,
        want: Requested,
        budget: &mut Budget,
    ) -> Option<Signed> {
        let [a_yes, a_no] = self.signed(a, [true, true], budget)?;
        let [b_yes, b_no] = self.signed(b, [true, true], budget)?;
        let yes = if want[POS] {
            let forward = disjunction([&a_no, &b_yes], budget)?;
            let reverse = disjunction([&a_yes, &b_no], budget)?;
            clauses::conjunction([forward, reverse], budget)?
        } else {
            vec![]
        };
        let no = if want[NEG] {
            let some = disjunction([&a_yes, &b_yes], budget)?;
            let missing = disjunction([&a_no, &b_no], budget)?;
            clauses::conjunction([some, missing], budget)?
        } else {
            vec![]
        };
        Some([yes, no])
    }
}

fn group(
    conjunction: bool,
    requested: bool,
    children: Vec<Cnf>,
    budget: &mut Budget,
) -> Option<Cnf> {
    if !requested {
        Some(vec![])
    } else if conjunction {
        clauses::conjunction(children, budget)
    } else {
        disjunction(&children, budget)
    }
}

#[cfg(test)]
mod tests;
