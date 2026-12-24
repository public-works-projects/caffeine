use super::*;

#[derive(Clone, Copy)]
enum Visit {
    Fresh,
    Except(Lit),
    Full,
}

struct Slice {
    rows: Vec<Visit>,
    seen: Vec<bool>,
    pending: Vec<Lit>,
}

pub(super) fn ancestors(
    db: &[Entry],
    root: usize,
    causes: &[Option<Cause>],
    budget: &mut Budget,
) -> Option<Vec<usize>> {
    budget.charge(db.len().checked_add(causes.len())?)?;
    let mut used = Slice {
        rows: vec![Visit::Fresh; db.len()],
        seen: vec![false; causes.len()],
        pending: vec![],
    };
    used.visit(db, root, None, budget)?;
    while let Some(lit) = used.pending.pop() {
        budget.charge(1)?;
        if let Cause::Row(id) = causes[lit]? {
            used.visit(db, id, Some(lit), budget)?;
        }
    }
    budget.charge(db.len())?;
    Some(
        used.rows
            .iter()
            .enumerate()
            .filter_map(|(i, visit)| (!matches!(visit, Visit::Fresh)).then_some(i))
            .collect(),
    )
}

impl Slice {
    fn visit(
        &mut self,
        db: &[Entry],
        id: usize,
        omit: Option<Lit>,
        budget: &mut Budget,
    ) -> Option<()> {
        match self.rows[id] {
            Visit::Fresh => {
                let clause = &db[id].clause;
                budget.charge(clause.len())?;
                self.rows[id] = omit.map_or(Visit::Full, Visit::Except);
                for &lit in clause {
                    if Some(lit) != omit {
                        self.push(lit ^ 1, budget)?;
                    }
                }
            }
            Visit::Except(lit) if Some(lit) != omit => {
                // Two distinct outputs together use all the inputs. The
                // first visit already queued every other member.
                self.rows[id] = Visit::Full;
                self.push(lit ^ 1, budget)?;
            }
            _ => {}
        }
        Some(())
    }

    fn push(&mut self, lit: Lit, budget: &mut Budget) -> Option<()> {
        if !self.seen[lit] {
            budget.charge(1)?;
            self.seen[lit] = true;
            self.pending.push(lit);
        }
        Some(())
    }
}
