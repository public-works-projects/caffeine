//! R-STEPS-33. [Gentzen1935I] §II.2.21, [Pfenning2023NaturalDeduction]
//! §§3–5. One fresh label per hypothesis. A lexical wall is an additional
//! restriction on reuse, independent of the set of free hypotheses.
use super::branches::Note;
use super::judge::LINE;
use super::*;
use caffeine_language::key::Key;
use caffeine_propagator::{Core, Line, Reason};

/// A list of branches. How the text wrote it matters only for display.
pub struct Block<'a> {
    pub start: usize,
    pub form: &'static str,
    pub(super) parent: usize,
    pub branches: Vec<usize>,
    pub end: Option<usize>,
    pub lifted: Vec<usize>,
    pub note: Option<Note>,
    /// What a `match` asks of its values.
    pub cases: Option<caffeine_propagator::Cases<'a>>,
}

impl Block<'_> {
    /// An `if` without `else` leaves a gap on purpose.
    pub(super) fn partial(&self) -> bool {
        self.form == "if" && self.branches.len() == 1
    }
}

/// One branch as the reader found it.
pub struct Branch<'a> {
    pub heading: String,
    pub heading_span: Span,
    pub body_span: Span,
    // The heading with its brace.
    pub opening: Span,
    pub supposes: Vec<Formula<'a>>,
    // The names that it gives.
    pub names: Vec<&'a str>,
}

pub struct Arm {
    // Its number among the blocks of the proof.
    pub block: usize,
    pub heading: String,
    pub heading_span: Span,
    pub body_span: Span,
    pub guards: Vec<usize>,
    pub end: Option<usize>,
    // Whether it supposes again the open paths around the block.
    pub(super) again: bool,
}

/// Where a formula held by braces is true without them, and why.
pub struct Outside {
    pub scope: usize,
    pub rows: Vec<usize>,
    approval: Approval,
}

impl<'a> Proof<'a> {
    // A single flat path can enclose a block. With incomparable paths,
    // use their common ancestor, never the union of their assumptions. A
    // branch can suppose those paths again, see `again.rs`.
    fn block_parent(&mut self, span: &Span) -> Result<usize> {
        self.charge(self.scopes.len(), span)?;
        let mut children = vec![vec![]; self.scopes.len()];
        for (id, scope) in self.scopes.iter().enumerate().skip(self.active + 1) {
            if scope.frame == self.active {
                children[scope.parent.unwrap()].push(id);
            }
        }
        let mut parent = self.active;
        while let [only] = children[parent].as_slice() {
            parent = *only;
        }
        Ok(parent)
    }

    // Whether a row says this here. An implication from a deeper line does
    // not, and a heading only supposes it.
    fn stands(&mut self, scope: usize, formula: &Formula<'a>, span: &Span) -> Result<bool> {
        let row = self.row_for(scope, &Key::of(formula), span)?;
        let row = row.map(|row| &self.facts[row]);
        Ok(row.is_some_and(|row| !row.conditional() && !matches!(row.origin, Origin::Assume)))
    }

    pub fn begin_block(&mut self, form: &'static str, start: usize) -> Result<usize> {
        let parent = self.block_parent(&(start..start + form.len()))?;
        self.blocks.push(Block {
            start,
            form,
            parent,
            branches: vec![],
            end: None,
            lifted: vec![],
            note: None,
            cases: None,
        });
        Ok(self.blocks.len() - 1)
    }

    pub fn enter(&mut self, block: usize, branch: Branch<'a>) -> Result<()> {
        let span = branch.opening;
        let guards = branch.supposes;
        let mut arm = Arm {
            block,
            heading: branch.heading,
            heading_span: branch.heading_span,
            body_span: branch.body_span,
            guards: vec![],
            end: None,
            again: false,
        };
        let parent = self.blocks[block].parent;
        self.blocks[block].branches.push(self.scopes.len());
        if !branch.names.is_empty() {
            self.names.push((self.scopes.len(), branch.names));
        }
        #[cfg(test)]
        caffeine_propagator::deaf::step("heading");
        self.atomic(&span, |proof| {
            let frame = proof.scopes.len();
            let first = proof.facts.len();
            proof.charge(1 + guards.len() + proof.scopes[parent].context.len(), &span)?;
            let mut context = proof.scopes[parent].context.clone();
            for id in first..first + guards.len() {
                arm.guards.push(id);
                context.insert(id, id);
            }
            proof.scopes.push(Scope {
                label: first,
                context,
                frame,
                arm: Some(arm),
                parent: Some(parent),
                assumption: Some(first),
                again: None,
                span: span.clone(),
            });
            proof.active = frame;
            proof.has_blocks = true;
            for guard in guards {
                proof.record(frame, guard, Origin::Assume, &span)?;
            }
            let guards: Vec<_> = (first..proof.facts.len()).collect();
            // Freeze both sides of the join before opening anything.
            // In particular, a consequent iff waits for a later edge.
            let visible = proof.visible_ids(parent, &span)?;
            let visible: Vec<_> = visible.into_iter().filter(|&id| id < first).collect();
            proof.open_heading(frame, &visible, &guards, &span)
        })
    }

    /// What the heading opens at this scope among the rows before it.
    pub(super) fn open_heading(
        &mut self,
        scope: usize,
        visible: &[usize],
        heading: &[usize],
        span: &Span,
    ) -> Result<()> {
        for &source in visible {
            let formula = &self.facts[source].formula;
            if matches!(
                formula,
                Formula::Atomic(_) | Formula::And(_) | Formula::Or(_)
            ) {
                continue;
            }
            let width = formula.to_string().len();
            self.charge(1 + width, span)?;
            let ways = self.facts[source].ways();
            for &assumption in heading {
                self.charge(1, span)?;
                let supposed = &self.facts[assumption].same;
                let Some((_, result)) = ways.iter().find(|(head, _)| head == supposed) else {
                    continue;
                };
                // What a deeper line shows can come many times over. An
                // implication from a line is kept, as `assume` needs it.
                let shown = match result {
                    Formula::Implies(..) => self.headings(source) > 1,
                    _ => self.facts[source].conditional(),
                };
                if !(shown && self.stands(scope, result, span)?) {
                    let new = self.facts.len();
                    self.record_opened(scope, result.clone(), (source, assumption), span)?;
                    if self.facts[source].conditional() {
                        self.drop_repeated(new, span)?;
                    }
                }
            }
        }
        Ok(())
    }

    // Take back an opened row if the same place has it already and needs no
    // more suppositions for it. Nested branches would multiply such copies.
    fn drop_repeated(&mut self, new: usize, span: &Span) -> Result<()> {
        let Some(fact) = self.facts.get(new) else {
            return Ok(());
        };
        let guards = self.scopes[fact.scope].guards();
        let needs = |a: &usize| guards.contains(a) || fact.support.contains(a);
        let mut cost = 0;
        let repeated = self.stating(&fact.key).any(|id| {
            let old = &self.facts[id];
            cost += 1 + old.support.len();
            id < new
                && old.scope == fact.scope
                && old.formula == fact.formula
                && matches!(old.origin, Origin::Opened { .. })
                && old.support.iter().all(needs)
        });
        if repeated {
            self.truncate_facts(new);
        }
        self.charge(cost, span)
    }
}

// R-STEPS-33. [Pfenning2004Hypotheses] §2.3, theorem 2.1. Ask the same
// question further out: do the rows there, and the rule named on the line
// itself, give the formula? The proof first found inside does not matter.
impl<'a> Proof<'a> {
    /// The rule that a line lifted out of its braces still rests on. It is
    /// the one named on the line inside.
    pub fn lifted_rule(&self, fact: &Fact<'a>) -> Option<&Term<'a>> {
        let Origin::Selected {
            reading: "unrestrict",
            cited,
            ..
        } = &fact.origin
        else {
            return None;
        };
        // With no supposition to drop, the row inside is itself enough.
        let inside = cited.first().filter(|row| !row.under.is_empty())?;
        match &self.facts[inside.id].origin {
            Origin::Application { reason, .. } => Some(reason),
            _ => None,
        }
    }

    pub fn destination(
        &self,
        core: &mut Core<'a>,
        id: usize,
        end: usize,
        work: &mut usize,
    ) -> Option<Option<Outside>> {
        let formula = &self.facts[id].formula;
        let Some(held) = self.held_outside(core, id, work)? else {
            return Some(None);
        };
        *work = work.checked_sub(end.saturating_mul(1 + formula.to_string().len()))?;
        let known = self.facts[..end]
            .iter()
            .any(|f| self.ancestor(f.scope, held.scope) && f.formula == *formula);
        Some((!known).then_some(held))
    }

    // Also if a row there says it already.
    fn held_outside(
        &self,
        core: &mut Core<'a>,
        id: usize,
        work: &mut usize,
    ) -> Option<Option<Outside>> {
        let fact = &self.facts[id];
        let frame = self.scopes[fact.scope].frame;
        if frame == 0 || matches!(fact.origin, Origin::Assume) {
            return Some(None);
        }
        let line = Line {
            claim: &fact.formula,
            reason: Reason::Rule(fact.rule.as_ref().unwrap_or(&fact.formula)),
            floor: 0,
            usable: &|row, scope| self.usable(row, scope),
        };
        let supplied = fact.rule.is_some();
        let found = core.holds(fact.scope, line, supplied, work).ok()?;
        let mut found = found.filter(|held| held.place < frame);
        // It may need the path that the branch supposes again. That path can
        // repeat one still further out.
        if found.is_none() {
            for path in self.repeats(fact.scope) {
                let Some(held) = core.holds(path, line, supplied, work).ok()? else {
                    break;
                };
                found = Some(held);
            }
        }
        let Some(held) = found else {
            return Some(None);
        };
        Some(Some(Outside {
            scope: held.place,
            rows: held.rows,
            approval: held.approval,
        }))
    }

    // The path outside this brace that a scope inside it supposes again,
    // then the one that this path repeats, and so on outwards.
    fn repeats(&self, scope: usize) -> impl Iterator<Item = usize> {
        let once = |mut scope: usize| {
            while scope > self.scopes[scope].frame {
                if let Some(path) = self.scopes[scope].again {
                    return Some(path);
                }
                scope = self.scopes[scope].parent?;
            }
            None
        };
        std::iter::successors(once(scope), move |&path| once(path))
    }

    // Rows outside this brace that say it, though no line here does. One
    // for the place of the block, or for each path that the branch repeats.
    fn said_outside(&mut self, formula: &Formula<'a>, span: &Span) -> Result<Vec<usize>> {
        let again = (self.active..self.scopes.len()).flat_map(|scope| self.repeats(scope));
        let outer = self.scopes[self.active].parent.into_iter().chain(again);
        let outer: BTreeSet<_> = outer.collect();
        let mut found = vec![];
        for outer in outer {
            let row = self.row_for(outer, &Key::of(formula), span)?;
            let says = |&row: &usize| {
                let fact = &self.facts[row];
                !fact.conditional() && fact.formula == *formula && self.ancestor(fact.scope, outer)
            };
            found.extend(row.filter(says).filter(|row| !found.contains(row)));
        }
        Ok(found)
    }

    fn repeat(&mut self, row: usize, span: &Span) -> Result<()> {
        let (scope, formula) = (self.facts[row].scope, self.facts[row].formula.clone());
        let Some(approval) = self.confirm(&[row], &formula, span)? else {
            return fail("open", span.clone(), format!("Still need {formula}"));
        };
        let origin = Origin::Selected {
            reading: "unrestrict",
            citation: formula.to_string(),
            cited: rows(&[row]),
            partners: vec![],
            approval,
        };
        let new = self.facts.len();
        self.record(scope, formula, origin, span)?;
        // Another path may have it by the same suppositions.
        if let Some(fact) = self.facts.get_mut(new) {
            fact.notices = vec![Notice::Already(vec![row])];
        }
        Ok(())
    }

    pub(super) fn lift(&mut self, formula: Formula<'a>, span: &Span) -> Result<()> {
        let size = 1 + formula.to_string().len();
        self.charge(self.facts.len().saturating_mul(size), span)?;
        let mut work = LINE;
        let found = self.with_core(|proof, core| {
            // The outermost places, as for a line: one on each path.
            let mut found: Vec<(Outside, usize)> = vec![];
            for (id, f) in proof.facts.iter().enumerate() {
                if f.conditional()
                    || proof.scopes[f.scope].frame != proof.active
                    || f.formula != formula
                {
                    continue;
                }
                let next = proof.held_outside(core, id, &mut work)?;
                if let Some(next) = next
                    && !found
                        .iter()
                        .any(|(old, _)| proof.ancestor(old.scope, next.scope))
                {
                    found.retain(|(old, _)| !proof.ancestor(next.scope, old.scope));
                    found.push((next, id));
                }
            }
            Some(found)
        });
        let Some(found) = found else {
            return fail(
                "unsupported",
                span.clone(),
                Self::limit(&self.core, "Export work limit exceeded"),
            );
        };
        self.charge(LINE - work, span)?;
        if found.is_empty() {
            let said = self.said_outside(&formula, span)?;
            for &row in &said {
                self.repeat(row, span)?;
            }
            if !said.is_empty() {
                return Ok(());
            }
            return fail(
                "open",
                span.clone(),
                format!("Need an earlier {formula} held here only by braces"),
            );
        }
        for one in found {
            self.publish_outside(&formula, one, span)?;
        }
        Ok(())
    }

    fn publish_outside(
        &mut self,
        formula: &Formula<'a>,
        (outside, id): (Outside, usize),
        span: &Span,
    ) -> Result<()> {
        let Outside {
            scope,
            rows,
            approval,
        } = outside;
        // The line's own proof can use a brace that the formula never
        // needed. Then the rows found outside carry the export.
        let inner = self.facts[id].support.iter().copied();
        let under: Vec<_> = inner.filter(|&a| !self.usable(a, scope)).collect();
        let partners = if under.is_empty() {
            vec![]
        } else {
            let rows = self.witnesses(scope, &rows).into_iter();
            rows.map(|w| vec![w]).collect()
        };
        let origin = Origin::Selected {
            reading: "unrestrict",
            citation: formula.to_string(),
            cited: vec![Witness { id, under }],
            partners,
            approval,
        };
        // It may hold there already, as a row that a block lifted.
        let notices = self.prior_notice(scope, &Key::of(formula), span)?;
        let row = self.facts.len();
        self.record(scope, formula.clone(), origin, span)?;
        if let Some(row) = self.facts.get_mut(row) {
            row.notices = notices;
        }
        Ok(())
    }
}
