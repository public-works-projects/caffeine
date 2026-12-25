//! R-STEPS-33. [Gentzen1935I] §II.2.21, [Pfenning2023NaturalDeduction]
//! §§3–5. One fresh label per hypothesis. A lexical wall is an additional
//! restriction on reuse, independent of the set of free hypotheses.
use super::*;

pub(crate) struct Arm {
    pub block_id: usize,
    pub form: &'static str,
    pub heading: String,
    pub heading_span: Span,
    pub body_span: Span,
    pub guards: Vec<usize>,
    pub end: Option<usize>,
}

impl<'a> Proof<'a> {
    // A single flat path can enclose a block. With incomparable paths,
    // use their common ancestor, never the union of their assumptions.
    pub(crate) fn block_parent(&mut self, span: &Span) -> Result<usize> {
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

    pub(crate) fn enter(
        &mut self,
        parent: usize,
        mut arm: Arm,
        guards: Vec<Formula<'a>>,
        span: Span,
    ) -> Result<()> {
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
                span: span.clone(),
            });
            proof.active = frame;
            proof.has_blocks = true;
            for guard in guards {
                proof.record(frame, guard, Origin::Assume, &span)?;
            }
            let end = proof.facts.len();
            // Freeze both sides of the join before opening anything.
            // In particular, a consequent iff waits for a later edge.
            let visible = proof.visible_ids(parent, &span)?;
            for source in visible.into_iter().filter(|&id| id < first) {
                let width = match &proof.facts[source].formula {
                    Formula::Implies(head, _) => head.to_string().len(),
                    f @ Formula::Iff(..) => f.to_string().len(),
                    _ => continue,
                };
                proof.charge(1 + width, &span)?;
                for assumption in first..end {
                    if let Formula::Implies(head, _) = &proof.facts[source].formula
                        && std::mem::discriminant(head.as_ref())
                            != std::mem::discriminant(&proof.facts[assumption].formula)
                    {
                        proof.charge(1, &span)?;
                        continue;
                    }
                    proof.charge(1 + width, &span)?;
                    if let Some(result) = iff::opened(
                        &proof.facts[source].formula,
                        &proof.facts[assumption].formula,
                    ) {
                        proof.record(
                            frame,
                            result,
                            Origin::Opened { source, assumption },
                            &span,
                        )?;
                    }
                }
            }
            Ok(())
        })
    }
}

// [Pfenning2004Hypotheses] §2.3, theorem 2.1. The selected proof may
// omit a hypothesis. Its remaining sources must be available outside.
// A parent copy must be an actual export of that input, not a namesake.
impl<'a> Proof<'a> {
    pub(crate) fn destination(
        &self,
        id: usize,
        end: usize,
        work: &mut usize,
    ) -> Option<Option<usize>> {
        let fact = &self.facts[id];
        let frame = self.scopes[fact.scope].frame;
        if frame == 0 || matches!(fact.origin, Origin::Assume) {
            return Some(None);
        }
        let mut parent = self.scopes[frame].parent;
        let mut best = None;
        let inputs = fact.sources();
        let width = 1 + fact.formula.to_string().len();
        while let Some(scope) = parent {
            *work = work.checked_sub(1 + fact.support.len() + inputs.len())?;
            if !fact
                .support
                .iter()
                .all(|&a| self.ancestor(self.facts[a].scope, scope))
            {
                break;
            }
            let mut available = true;
            for &source in &inputs {
                if self.visible(&self.facts[source], scope, work)? {
                    continue;
                }
                *work = work.checked_sub(end)?;
                if !self.facts[..end].iter().any(|f| {
                    self.ancestor(f.scope, scope)
                        && matches!(&f.origin,
                        Origin::Selected{reading:"unrestrict",cited,..} if cited[0].id == source)
                }) {
                    available = false;
                    break;
                }
            }
            if !available {
                break;
            }
            best = Some(scope);
            parent = self.scopes[scope].parent;
        }
        let Some(dest) = best else { return Some(None) };
        *work = work.checked_sub(end.saturating_mul(width))?;
        if self.facts[..end]
            .iter()
            .any(|f| self.ancestor(f.scope, dest) && f.formula == fact.formula)
        {
            return Some(None);
        }
        Some(Some(dest))
    }

    pub(super) fn lift(&mut self, formula: Formula<'a>, span: &Span) -> Result<()> {
        self.charge(
            self.facts
                .len()
                .saturating_mul(1 + formula.to_string().len()),
            span,
        )?;
        let mut work = self.work;
        let mut found = None;
        for (id, f) in self.facts.iter().enumerate() {
            if f.conditional() || self.scopes[f.scope].frame != self.active || f.formula != formula
            {
                continue;
            }
            let Some(candidate) = self.destination(id, self.facts.len(), &mut work) else {
                return fail(
                    "unsupported",
                    span.clone(),
                    "Steps export work limit exceeded",
                );
            };
            if let Some(dest) = candidate
                && found.is_none_or(|(old, _)| dest < old)
            {
                found = Some((dest, id));
            }
        }
        self.charge(self.work.saturating_sub(work), span)?;
        let Some((scope, id)) = found else {
            return fail(
                "open",
                span.clone(),
                format!("Need an earlier {formula} held here only by braces"),
            );
        };
        let origin = Origin::Selected {
            reading: "unrestrict",
            citation: formula.to_string(),
            premise_rebinding: None,
            cited: rows(&[id]),
            partners: vec![],
        };
        self.record(scope, formula, origin, span)
    }
}
