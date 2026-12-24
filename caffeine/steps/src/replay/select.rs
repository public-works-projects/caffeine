//! R-STEPS-24. Choose a reading independently at each destination.
//! Every candidate sees exactly the prefix before this line.
use super::*;
use crate::key::Key;

pub(super) struct Site<'p, 'a> {
    pub proof: &'p mut Proof<'a>,
    pub scope: usize,
    pub target: &'p Formula<'a>,
    pub reason: &'p Formula<'a>,
    pub span: &'p Span,
    pub cited: &'p [Witness],
    pub issue: &'p mut Option<String>,
}

impl<'a> Proof<'a> {
    pub(super) fn select(
        &mut self,
        target: Formula<'a>,
        reason: Formula<'a>,
        lem: Option<String>,
        span: &Span,
    ) -> Result<()> {
        let ids = if lem.is_some() {
            vec![Some(vec![]); self.scopes.len()]
        } else {
            self.cited(&reason, span)?
        };
        if ids.iter().all(Option::is_none) {
            return fail(
                "open",
                span.clone(),
                format!("Still need {reason} before using it"),
            );
        }
        let direct = match (&lem, &reason) {
            (Some(label), _) => self.applications(&target, &reason, Citation::Lem(label), span),
            (_, Formula::Atomic(atom @ Atom::Equal(..)))
                if target.atom().is_some() && !target.same_key(&reason) =>
            {
                self.place_replacement(&target, atom, span)
            }
            (_, Formula::Iff(..)) if !target.same_key(&reason) => {
                self.place_equivalence(&target, &reason, span)
            }
            _ => self.applications(&target, &reason, Citation::Local(&ids), span),
        };
        let mut primary = BTreeMap::new();
        let mut error = match direct {
            Ok(plans) => {
                primary.extend(plans);
                None
            }
            Err(e) if e.status == "unsupported" => return Err(e),
            Err(e) => Some(e),
        };
        let mut introduce = None;
        let mut issue = None;
        let mut covered = vec![false; self.scopes.len()];
        let mut plans = vec![];
        for (scope, evidence) in ids.iter().enumerate() {
            if self.scopes[scope].parent.is_some_and(|p| covered[p]) {
                covered[scope] = true;
                continue;
            }
            let Some(cited) = evidence else { continue };
            let mut origin = primary.remove(&scope);
            if origin.is_none() && target != reason {
                // Charge once, only if a direct reading left a site open.
                if introduce.is_none() {
                    introduce = Some(
                        lem.is_none()
                            && matches!(target, Formula::Or(_))
                            && self.has_disjunct(&target, &Key::of(&reason), span)?,
                    );
                }
                let mut site = Site {
                    proof: self,
                    scope,
                    target: &target,
                    reason: &reason,
                    span,
                    cited,
                    issue: &mut issue,
                };
                origin = if introduce == Some(true) {
                    Some(site.selected("or_intro", reason.to_string(), vec![]))
                } else {
                    site.alternative(lem.as_deref())?
                };
            }
            if let Some(origin) = origin {
                covered[scope] = true;
                plans.push((scope, origin));
                if scope == 0 {
                    break;
                }
            }
        }
        if plans.is_empty() {
            let mut failure = error
                .take()
                .expect("an eligible direct reading yields a placement");
            explain(&mut failure, issue, &reason, &target);
            return Err(failure);
        }
        for (scope, origin) in plans {
            self.record(scope, target.clone(), origin, span)?;
        }
        Ok(())
    }

    // R-STEPS-27. [Gentzen1935I] §II.2.21, OE, p. 186. Each edge
    // back to the written root introduces one disjunction. Compare the
    // cited proof only against whole alternatives. Never weaken false.
    fn has_disjunct(&mut self, target: &Formula, cited: &Key, span: &Span) -> Result<bool> {
        let Formula::Or(parts) = target else {
            return Ok(false);
        };
        if matches!(cited, Key::Or(xs) if xs.is_empty()) {
            return Ok(false);
        }
        for part in parts {
            self.charge(1 + part.to_string().len(), span)?;
            if Key::of(part) == *cited || self.has_disjunct(part, cited, span)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

fn explain(
    error: &mut crate::Diagnostic,
    issue: Option<String>,
    reason: &Formula,
    target: &Formula,
) {
    if let Some(detail) = issue {
        error.message = if error.status == "open" {
            format!("{}. {detail}", error.message)
        } else {
            detail
        };
        error.status = "open";
    } else if matches!(target, Formula::Or(_))
        && matches!(reason, Formula::Atomic(Atom::Predicate(_)))
    {
        error.status = "open";
        error.message = format!(
            "Cannot derive `{target}` from `{reason}` here. Cite an established alternative"
        );
    } else if reason != target && matches!(reason, Formula::Atomic(Atom::Predicate(_))) {
        error.status = "open";
        error.message = format!(
            "Found {reason}, but no checked implication or replacement gives {target} here"
        );
    }
}

impl<'a> Site<'_, 'a> {
    pub(super) fn selected(
        &self,
        reading: &'static str,
        label: String,
        partners: Vec<Vec<Witness>>,
    ) -> Origin<'a> {
        Origin::Selected {
            reading,
            citation: label,
            cited: self.cited.to_vec(),
            partners,
        }
    }

    fn alternative(&mut self, lem: Option<&str>) -> Result<Option<Origin<'a>>> {
        if let Formula::Or(parts) = self.reason {
            let label = lem.map_or_else(|| self.reason.to_string(), str::to_owned);
            if let Some(arms) = self.cover(parts)? {
                return Ok(Some(self.selected("cover", label, arms)));
            }
        }
        if lem.is_none() {
            self.partner()
        } else {
            Ok(None)
        }
    }

    // [Pfenning2023NaturalDeduction] §5, elimination of disjunction.
    // [Lovas2009Classical] L7.2–3 supplies only the major premise of lem.
    fn cover(&mut self, parts: &[Formula<'a>]) -> Result<Option<Vec<Vec<Witness>>>> {
        let mut groups = vec![];
        for part in parts {
            let key = Key::of(part);
            let mut found = false;
            let mut hit = None;
            self.proof.charge(
                self.proof
                    .scopes
                    .len()
                    .saturating_mul(1 + part.to_string().len()),
                self.span,
            )?;
            for child in 1..self.proof.scopes.len() {
                let edge = &self.proof.scopes[child];
                if edge.parent != Some(self.scope) {
                    continue;
                }
                let a = edge.assumption.unwrap();
                if self.proof.facts[a].key != key {
                    continue;
                }
                found = true;
                if let Some(ids) = self.arm_support(child, a)? {
                    hit = Some(discharge_at(ids, a));
                    break;
                }
            }
            let Some(ids) = hit else {
                self.issue.get_or_insert_with(|| {
                    if found {
                        format!("Cover still needs {} under {part}", self.target)
                    } else {
                        format!("Cover needs a direct supposition of {part} here")
                    }
                });
                return Ok(None);
            };
            groups.push(ids);
        }
        Ok(Some(groups))
    }

    // An inherited result must not hide an actual proof using the arm.
    // Prefer that proof before ordinary structural demand at this child.
    pub(super) fn arm_support(
        &mut self,
        child: usize,
        assumption: usize,
    ) -> Result<Option<Vec<Witness>>> {
        let size = self.target.to_string().len() + 1;
        self.proof
            .charge(self.proof.facts.len().saturating_mul(size), self.span)?;
        let key = Key::of(self.target);
        if let Some(id) = self.proof.facts.iter().position(|f| {
            f.scope == child
                && f.support.binary_search(&assumption).is_ok()
                && (f.key.projects(&key) || f.directions.binary_search(&key).is_ok())
        }) {
            return Ok(Some(rows(&[id])));
        }
        // The dependent proof may have been drawn once on a different
        // path. Prefer it over a vacuous inherited result as well.
        let mut work = self.proof.work;
        for (id, f) in self.proof.facts.iter().enumerate() {
            if self.proof.ancestor(f.scope, child)
                || !(f.key.projects(&key) || f.directions.binary_search(&key).is_ok())
            {
                continue;
            }
            let Some(visible) = self.proof.visible(f, child, &mut work) else {
                return fail(
                    "unsupported",
                    self.span.clone(),
                    "Steps arm work limit exceeded",
                );
            };
            if visible
                && f.support.iter().any(|&a| {
                    a == assumption
                        || (!self.proof.ancestor(self.proof.facts[a].scope, child)
                            && self.proof.label(a) == self.proof.label(assumption))
                })
            {
                self.proof.work = work;
                return Ok(Some(rows(&[id])));
            }
        }
        self.proof.work = work;
        self.support(child, self.target)
    }

    pub(super) fn support(&mut self, scope: usize, f: &Formula) -> Result<Option<Vec<Witness>>> {
        let mut work = self.proof.work;
        let result = self
            .proof
            .visible_support(scope, f, self.proof.facts.len(), &mut work);
        self.proof.work = work;
        result.map_err(|mut e| {
            e.span = self.span.clone();
            e
        })
    }
}
