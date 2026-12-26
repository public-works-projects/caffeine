//! [Pfenning2004Hypotheses] §2.3, theorem 2.1, exchange. A line is asked on
//! every open path. A block stands once, where all open paths meet. So when
//! a line of a branch needs one of them, the branch supposes those paths
//! again: `A` and then the case is the case and then `A`. What it shows
//! there goes out like the result of any `assume` in it.
use super::*;
use caffeine_propagator::{Answer, Exhausted, Reason, Verdict};

impl<'a> Proof<'a> {
    /// Check a line. If the branch does not give it, the paths around the
    /// block are supposed again, once, and the line is checked there.
    pub(super) fn on_paths(
        &mut self,
        book: &Book<'a>,
        line: Line<'a>,
        span: &Span,
        fuel: &mut usize,
    ) -> Result<()> {
        let spare = (!self.around().is_empty()).then(|| line.clone());
        let before = *fuel;
        let first = self.atomic(span, |proof| proof.transition(book, line, span, fuel));
        let (Err(error), Some(line)) = (&first, spare) else {
            return first;
        };
        if error.status == "unsupported" {
            return first;
        }
        self.suppose_again(span)?;
        *fuel = before;
        let again = self.atomic(span, |proof| proof.transition(book, line, span, fuel));
        match again {
            Err(other) if other.status != "unsupported" => first,
            again => again,
        }
    }

    // The paths that this branch could suppose again: each scope with the
    // one outside it, or none if that is where a block stands. A branch
    // around this one that repeats its own paths has them already.
    fn around(&self) -> Vec<(usize, Option<usize>)> {
        let mut roots = vec![];
        let mut branch = self.active;
        while let Some(arm) = self.scopes[branch].arm.as_ref().filter(|arm| !arm.again) {
            let parent = self.blocks[arm.block].parent;
            roots.push(parent);
            branch = self.scopes[parent].frame;
        }
        let mut found: Vec<(usize, Option<usize>)> = vec![];
        for (id, scope) in self.scopes[..self.active].iter().enumerate() {
            let Some(outer) = scope.parent.filter(|_| scope.arm.is_none()) else {
                continue;
            };
            let on_path = |id: usize| self.ancestor(id, self.active);
            if found.iter().any(|one| one.0 == outer) {
                found.push((id, Some(outer)));
            } else if roots.contains(&outer) && !on_path(id) {
                found.push((id, None));
            }
        }
        found
    }

    fn suppose_again(&mut self, span: &Span) -> Result<()> {
        let (branch, around) = (self.active, self.around());
        if around.is_empty() {
            return Ok(());
        }
        // What the branch has opened so far goes on from each path as well.
        let own = self.scopes.iter().enumerate().skip(branch + 1);
        let own = own.filter(|(_, scope)| scope.frame == branch);
        let own: Vec<_> = own.map(|(id, scope)| (id, scope.parent)).collect();
        self.atomic(span, |proof| {
            let first = proof.scopes[branch].assumption.expect("a branch supposes");
            let headings = proof.suppositions(branch);
            let mut places = BTreeMap::new();
            for &(old, outer) in &around {
                let outer = outer.map_or(branch, |outer| places[&outer]);
                let new = proof.copy_scope(old, outer, Some(old), span)?;
                places.insert(old, new);
                // What the headings open among the rows of that path alone.
                let mut rows = proof.visible_ids(old, span)?;
                rows.retain(|&id| id < first && !proof.usable(id, outer));
                proof.open_heading(new, &rows, &headings, span)?;
            }
            let goes_on: BTreeSet<_> = around.iter().filter_map(|path| path.1).collect();
            for (_, &end) in places.iter().filter(|(old, _)| !goes_on.contains(old)) {
                let mut places = BTreeMap::from([(branch, end)]);
                for &(old, outer) in &own {
                    let outer = places[&outer.expect("below the brace")];
                    let new = proof.copy_scope(old, outer, None, span)?;
                    places.insert(old, new);
                }
            }
            Ok(())
        })?;
        let arm = self.scopes[branch].arm.as_mut();
        arm.expect("a branch").again = true;
        Ok(())
    }

    // Suppose in this branch, under `outer`, what another scope supposes.
    fn copy_scope(
        &mut self,
        old: usize,
        outer: usize,
        again: Option<usize>,
        span: &Span,
    ) -> Result<usize> {
        let scope = &self.scopes[old];
        let label = scope.label;
        let a = scope.assumption.expect("an `assume`");
        let formula = self.facts[a].formula.clone();
        self.charge(1 + self.scopes[outer].context.len(), span)?;
        let mut context = self.scopes[outer].context.clone();
        context.insert(label, self.facts.len());
        let new = self.scopes.len();
        self.scopes.push(Scope {
            frame: self.active,
            arm: None,
            label,
            context,
            parent: Some(outer),
            assumption: Some(self.facts.len()),
            again,
            span: span.clone(),
        });
        self.record(new, formula, Origin::Assume, span)?;
        Ok(new)
    }

    fn is_again(&self, mut scope: usize) -> bool {
        while scope > self.active {
            if self.scopes[scope].again.is_some() {
                return true;
            }
            scope = self.scopes[scope].parent.expect("below the brace");
        }
        false
    }

    /// Ask a line on every open path. What holds in the whole branch is not
    /// asked again on the paths that the branch repeats.
    pub(super) fn ask_paths(
        &mut self,
        claim: &Formula<'a>,
        reason: Reason<'_, 'a>,
        brief: bool,
        work: &mut usize,
    ) -> std::result::Result<(Vec<usize>, Vec<Answer>), Exhausted> {
        let leaves = self.leaves().into_iter();
        let (again, mut leaves): (Vec<_>, Vec<_>) = leaves.partition(|&leaf| self.is_again(leaf));
        if leaves.is_empty() {
            leaves.push(self.active);
        }
        let mut answers = self.judge(&leaves, claim, reason, brief, work)?;
        let places = answers.iter().filter_map(|answer| match answer.verdict {
            Verdict::Proven { place, .. } => Some(place),
            _ => None,
        });
        let places: Vec<_> = places.collect();
        if again.is_empty() || places.contains(&self.active) {
            return Ok((leaves, answers));
        }
        match self.judge(&again, claim, reason, brief, work) {
            Ok(more) => {
                leaves.extend(again);
                answers.extend(more);
            }
            Err(error) if places.is_empty() => return Err(error),
            Err(_) => (),
        }
        Ok((leaves, answers))
    }

    /// `assume` opens a line of the branch at the end of each repeated path as
    /// well. Opened further out too, the paths would double with each block.
    pub(super) fn licences_again(&self, head: &Formula, groups: &mut BTreeMap<usize, Vec<usize>>) {
        let label = self.label_for(head);
        let again = self.scopes.iter().skip(self.active);
        let again = again.filter(|scope| scope.again.is_some());
        let goes_on: BTreeSet<_> = again.filter_map(|scope| scope.parent).collect();
        for (id, scope) in self.scopes.iter().enumerate().skip(self.active) {
            if scope.frame == self.active
                && scope.again.is_some()
                && !goes_on.contains(&id)
                && !scope.context.contains_key(&label)
                && groups.keys().any(|&outer| self.ancestor(outer, id))
            {
                groups.entry(id).or_default();
            }
        }
    }
}
