use super::*;

impl<'a> Folder<'a, '_> {
    pub(super) fn row(&mut self, row: &Formula<'a>) -> Option<()> {
        let Some(cache) = self.compiler.cache.clone() else {
            return self.visit(row, true, true, None);
        };
        let Some(key) = self.compiler.shape(row, true, self.budget)? else {
            return self.visit(row, true, true, None);
        };
        if let Some(names) = cache.plan(&key) {
            self.budget.charge(weight(&names)?)?;
            return self.merge_names(&names);
        }
        // Each guard proposal belongs to its whole authored row. A
        // subformula at another occurrence may have different guards.
        let before = std::mem::take(&mut self.names);
        self.visit(row, true, true, None)?;
        let proposed = std::mem::replace(&mut self.names, before);
        cache.remember_plan(key, &proposed, weight(&proposed)?);
        self.merge_names(&proposed)
    }

    fn merge_names(&mut self, proposed: &Names) -> Option<()> {
        for (name, offers) in proposed {
            self.budget
                .charge(name.weight()?.checked_mul(search_cost(self.names.len()))?)?;
            let entry = self.names.entry(name.clone()).or_default();
            for (existing, proposed) in entry.iter_mut().zip(offers) {
                for offer in proposed {
                    self.budget
                        .charge((offer.len() + 1).checked_mul(search_cost(existing.len()))?)?;
                    existing.insert(offer.clone());
                }
            }
        }
        Some(())
    }
}

fn weight(names: &Names) -> Option<usize> {
    names.iter().try_fold(0usize, |total, (name, offers)| {
        total
            .checked_add(1 + name.weight()?)?
            .checked_add(offers.iter().flatten().map(|guard| 1 + guard.len()).sum())
    })
}
