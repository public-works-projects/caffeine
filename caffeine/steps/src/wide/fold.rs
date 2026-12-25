//! R-STEPS-28. [GwynneKullmann2013] §7, auxiliary variables and
//! propagation. Steps restricts names to complete two-sided matches
//! of original cells. The guard and citation policies are local.
use super::*;
use crate::syntax::Formula;
use std::collections::{BTreeMap, BTreeSet};

mod candidates;
mod guards;
pub(super) mod matching;
#[cfg(test)]
mod tests;

pub(super) fn extend<'a>(
    rows: &[&Formula<'a>],
    data: &mut Database,
    compiler: &mut Compiler<'a>,
    budget: &mut Budget,
) -> Option<()> {
    let mut folder = Folder {
        names: BTreeMap::new(),
        next: compiler.atoms().checked_mul(2)?,
        compiler,
        db: &mut data.db,
        budget,
    };
    for row in rows {
        folder.row(row)?;
    }
    folder.binary_complements(&data.base)?;
    folder.finish(&data.base, &data.postings)
}

struct Folder<'a, 'b> {
    names: Names,
    next: Lit,
    compiler: &'b mut Compiler<'a>,
    db: &'b mut Vec<Entry>,
    budget: &'b mut Budget,
}

pub(super) type Names = BTreeMap<Name, [BTreeSet<Clause>; 2]>;

#[derive(Clone, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Name {
    positive: Cnf,
    negative: Cnf,
    variables: BTreeSet<Lit>,
}

impl<'a> Folder<'a, '_> {
    fn visit(
        &mut self,
        formula: &Formula<'a>,
        outer: bool,
        positive: bool,
        guard: Option<guards::Guard<'_, 'a>>,
    ) -> Option<()> {
        self.budget.charge(1)?;
        match formula {
            Formula::Atomic(_) | Formula::False => Some(()),
            Formula::Not(inner) => self.visit(inner, outer, !positive, guard),
            Formula::And(_) if outer && positive => {
                children(formula, |child| self.visit(child, true, true, None))
            }
            _ => {
                self.formula_name(formula, positive, guard)?;
                guards::children(formula, positive, |child, sign, offer| {
                    self.visit(child, false, sign, offer)
                })
            }
        }
    }

    fn formula_name(
        &mut self,
        formula: &Formula<'a>,
        sign: bool,
        guard: Option<guards::Guard<'_, 'a>>,
    ) -> Option<()> {
        let positive = self.compiler.compile(formula, true, self.budget)?;
        if positive.len() < 2 {
            return Some(());
        }
        let negative = self.compiler.compile(formula, false, self.budget)?;
        if negative.len() < 2 {
            return Some(());
        }
        let mut variables = BTreeSet::new();
        self.variables(formula, &mut variables)?;
        let offers = if let Some(guard) = guard {
            guard.clauses(self.compiler, self.budget)?
        } else {
            vec![]
        };
        self.consider(
            Name {
                positive,
                negative,
                variables,
            },
            sign,
            offers,
        )
    }

    fn variables(&mut self, formula: &Formula<'a>, out: &mut BTreeSet<Lit>) -> Option<()> {
        self.budget.charge(1)?;
        if let Formula::Atomic(atom) = formula {
            let literal = self.compiler.atom_id(atom, self.budget)?;
            self.budget.charge(search_cost(out.len()))?;
            out.insert(literal);
            Some(())
        } else {
            children(formula, |child| self.variables(child, out))
        }
    }

    fn binary_complements(&mut self, base: &BTreeMap<Clause, usize>) -> Option<()> {
        for cell in base.keys() {
            self.budget.charge(1)?;
            let &[left, right] = cell.as_slice() else {
                continue;
            };
            let opposite = [left ^ 1, right ^ 1];
            if left > opposite[0] {
                continue;
            }
            self.budget.charge(2 * search_cost(base.len()))?;
            if base.contains_key(opposite.as_slice()) {
                let name = Name {
                    positive: vec![cell.clone(), opposite.to_vec()],
                    negative: vec![vec![left, right ^ 1], vec![left ^ 1, right]],
                    variables: BTreeSet::from([left & !1, right & !1]),
                };
                self.consider(name, true, vec![])?;
            }
        }
        Some(())
    }

    fn consider(&mut self, mut name: Name, mut sign: bool, offers: Cnf) -> Option<()> {
        // Equivalent opposite names can share a gate with reversed signs.
        let weight = name.weight()?;
        self.budget
            .charge(weight.checked_mul(search_cost(self.names.len()))?)?;
        if name.positive > name.negative {
            std::mem::swap(&mut name.positive, &mut name.negative);
            sign = !sign;
        }
        let variables = &name.variables;
        let mut overlaps = Vec::new();
        for offer in offers {
            self.budget
                .charge(offer.len().checked_mul(search_cost(variables.len()))?)?;
            if offer
                .iter()
                .any(|literal| variables.contains(&(literal & !1)))
            {
                overlaps.push(offer);
            }
        }
        let selected = &mut self.names.entry(name).or_default()[usize::from(!sign)];
        for offer in overlaps {
            self.budget.charge(
                offer
                    .len()
                    .checked_add(1)?
                    .checked_mul(search_cost(selected.len()))?,
            )?;
            selected.insert(offer);
        }
        Some(())
    }

    fn finish(
        &mut self,
        base: &BTreeMap<Clause, usize>,
        postings: &matching::Postings,
    ) -> Option<()> {
        if self.names.is_empty() {
            return Some(());
        }
        let index = matching::Index::new(base, postings);
        for (name, offered) in std::mem::take(&mut self.names) {
            self.install(&index, &name, offered)?;
        }
        Some(())
    }

    fn install(
        &mut self,
        index: &matching::Index<'_>,
        name: &Name,
        [positive_offers, negative_offers]: [BTreeSet<Clause>; 2],
    ) -> Option<()> {
        let positive = index.groups(
            &name.positive,
            &name.variables,
            positive_offers,
            self.budget,
        )?;
        if positive.is_empty() {
            return Some(());
        }
        let negative = index.groups(
            &name.negative,
            &name.variables,
            negative_offers,
            self.budget,
        )?;
        if negative.is_empty() {
            return Some(());
        }
        let gate = self.next;
        self.next = gate.checked_add(2)?;
        self.emit_side(&name.positive, positive, gate)?;
        self.emit_side(&name.negative, negative, gate ^ 1)
    }

    fn emit_side(&mut self, cells: &Cnf, groups: Vec<matching::Group>, sign: Lit) -> Option<()> {
        // [GwynneKullmann2014] Towards a theory of good SAT representations,
        // §7. Definitional CNF adapted to both distributed signs of a selected
        // compound. The definition has no source dependencies.
        for cell in cells {
            self.budget.generated(cell.len().checked_add(1)?)?;
            let mut clause = cell.clone();
            clause.push(sign ^ 1);
            self.db.push(Entry {
                clause,
                sources: Vec::new(),
                marked: false,
            });
        }
        for group in groups {
            self.emit_group(group, sign)?;
        }
        Some(())
    }

    fn emit_group(&mut self, group: matching::Group, sign: Lit) -> Option<()> {
        let matching::Group {
            mut guard,
            witnesses,
        } = group;
        let mut sources = Vec::new();
        let mut marked = false;
        for index in witnesses {
            let entry = self.db.get(index)?;
            self.budget.charge(entry.sources.len().checked_add(1)?)?;
            sources.extend_from_slice(&entry.sources);
            marked |= entry.marked;
        }
        self.budget
            .charge(sources.len().checked_mul(search_cost(sources.len()))?)?;
        sources.sort_unstable();
        sources.dedup();
        self.budget.generated(guard.len().checked_add(1)?)?;
        guard.push(sign);
        self.db.push(Entry {
            clause: guard,
            sources,
            marked,
        });
        Some(())
    }
}

impl Name {
    fn weight(&self) -> Option<usize> {
        self.positive
            .iter()
            .chain(&self.negative)
            .try_fold(self.variables.len(), |weight, cell| {
                weight.checked_add(cell.len())?.checked_add(1)
            })
    }
}

fn children<'a>(
    formula: &Formula<'a>,
    mut visit: impl FnMut(&Formula<'a>) -> Option<()>,
) -> Option<()> {
    match formula {
        Formula::Not(inner) => visit(inner),
        Formula::And(parts) | Formula::Or(parts) => parts.iter().try_for_each(visit),
        Formula::Implies(left, right) | Formula::Iff(left, right) => {
            visit(left)?;
            visit(right)
        }
        Formula::Atomic(_) | Formula::False => Some(()),
    }
}

fn search_cost(size: usize) -> usize {
    (usize::BITS - size.leading_zeros()) as usize + 1
}
