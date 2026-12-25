//! R-STEPS-28. Check every destination against one frozen prefix.
//! Only the placement layer interprets evidence IDs as actual binders.
mod blocks;
mod cover;
mod direct;
mod views;
use super::special::Site;
use super::*;
use crate::key::Key;
use crate::wide::{self, Budget, Verdict};
use views::{Views, source_ids};

const LIMIT: &str =
    "Too much work for one step. State an intermediate result or divide the formula.";

pub(super) enum Citation<'a> {
    Rule(Term<'a>),
    Local,
}

struct LineCheck<'p, 'a> {
    target: &'p Formula<'a>,
    reason: &'p Formula<'a>,
    citation: Citation<'a>,
    span: &'p Span,
    budget: Budget,
    exhaustive: bool,
    issue: Option<String>,
    failure: Option<String>,
    idle: Option<String>,
}

// R-STEPS-30. A split true by form needs no proof by discharge.
// Never cite its own arm as the major premise via the identity A → A.
// An actual earlier split row remains eligible for direct citation.
fn split_by_form(reason: &Formula, budget: &mut Budget, span: &Span) -> Result<bool> {
    if !matches!(reason, Formula::Or(_)) {
        return Ok(false);
    }
    match wide::true_by_form(reason, budget) {
        Some(valid) => Ok(valid),
        None => fail("unsupported", span.clone(), LIMIT),
    }
}

impl<'a> Proof<'a> {
    pub(super) fn select(
        &mut self,
        target: Formula<'a>,
        reason: Formula<'a>,
        citation: Citation<'a>,
        span: &Span,
    ) -> Result<()> {
        let local = matches!(citation, Citation::Local);
        let mut diagnostic = None;
        let mut replacements = if local {
            self.rewrites(&target, &reason, span, &mut diagnostic)?
        } else {
            BTreeMap::new()
        };
        let mut budget = Budget::default();
        let openings = local && self.scopes.len() > 1;
        // Copying a known formula never needs case elimination.
        // Keep exact witnesses ahead of potentially large distribution.
        let exhaustive =
            openings && !target.same_key(&reason) && split_by_form(&reason, &mut budget, span)?;
        let ids = if openings && !exhaustive {
            self.cited(&reason, span)?
        } else {
            vec![None; self.scopes.len()]
        };
        let mut line = LineCheck {
            target: &target,
            reason: &reason,
            citation,
            span,
            budget,
            exhaustive,
            issue: None,
            failure: None,
            idle: None,
        };
        let mut covered = vec![false; self.scopes.len()];
        let mut plans = vec![];
        for (scope, evidence) in ids.iter().enumerate() {
            if self.scopes[scope].frame != self.active {
                continue;
            }
            if self.scopes[scope].parent.is_some_and(|p| covered[p]) {
                covered[scope] = true;
                continue;
            }
            if let Some((origin, notices)) = line.at(
                self,
                scope,
                evidence.as_deref(),
                replacements.remove(&scope),
            )? {
                covered[scope] = true;
                plans.push((scope, origin, notices));
            }
        }
        self.charge(line.budget.spent(), span)?;
        if plans.is_empty() {
            let message = line
                .idle
                .or(diagnostic)
                .or(line.failure)
                .or(line.issue)
                .unwrap_or_else(|| format!("Still need {reason} before using it"));
            return fail("open", span.clone(), message);
        }
        self.publish(&target, span, plans)
    }

    // Commit only after every incomparable placement has been checked.
    fn publish(
        &mut self,
        target: &Formula<'a>,
        span: &Span,
        plans: Vec<(usize, Origin<'a>, Vec<Notice>)>,
    ) -> Result<()> {
        for (scope, origin, notices) in plans {
            let before = self.facts.len();
            self.record(scope, target.clone(), origin, span)?;
            if let Some(row) = self.facts.get_mut(before) {
                row.notices = notices;
            }
        }
        Ok(())
    }

    fn rewrites(
        &mut self,
        target: &Formula<'a>,
        reason: &Formula<'a>,
        span: &Span,
        diagnostic: &mut Option<String>,
    ) -> Result<BTreeMap<usize, Origin<'a>>> {
        let result = match reason {
            Formula::Atomic(atom @ Atom::Equal(..))
                if target.atom().is_some() && !target.same_key(reason) =>
            {
                self.place_replacement(target, atom, span)
            }
            Formula::Iff(..) if !target.same_key(reason) => {
                self.place_equivalence(target, reason, span)
            }
            _ => return Ok(BTreeMap::new()),
        };
        match result {
            Ok(plans) => Ok(plans.into_iter().collect()),
            Err(e) if e.status == "open" => {
                *diagnostic = Some(e.message);
                Ok(BTreeMap::new())
            }
            Err(e) => Err(e),
        }
    }

    fn prior_notice(&mut self, visible: &[usize], key: &Key, span: &Span) -> Result<Vec<Notice>> {
        let size = key.formula().to_string().len() + 1;
        self.charge(visible.len().saturating_mul(size), span)?;
        if let Some(&id) = visible.iter().find(|&&i| self.facts[i].key == *key) {
            return Ok(vec![Notice::Already(vec![id])]);
        }
        let Key::And(parts) = key else {
            return Ok(vec![]);
        };
        let mut ids = BTreeSet::new();
        for part in parts {
            let Some(&id) = visible.iter().find(|&&i| self.facts[i].key == *part) else {
                return Ok(vec![]);
            };
            ids.insert(id);
        }
        if ids.is_empty() {
            return Ok(vec![]);
        }
        Ok(vec![Notice::Already(ids.into_iter().collect())])
    }

    pub(super) fn visible_ids(&mut self, scope: usize, span: &Span) -> Result<Vec<usize>> {
        self.charge(self.facts.len(), span)?;
        let mut visible = vec![];
        for (id, f) in self.facts.iter().enumerate() {
            let mut work = self.work;
            let Some(ok) = self.visible(f, scope, &mut work) else {
                return fail(
                    "unsupported",
                    span.clone(),
                    "Steps visibility work limit exceeded",
                );
            };
            self.work = work;
            if ok {
                visible.push(id)
            }
        }
        visible.sort_by_key(|&id| {
            let src = self.facts[id].scope;
            (
                self.facts[id].conditional(),
                !self.ancestor(src, scope),
                src,
            )
        });
        Ok(visible)
    }
}

type Placement<'a> = Option<(Origin<'a>, Vec<Notice>)>;

impl<'a> LineCheck<'_, 'a> {
    fn at(
        &mut self,
        proof: &mut Proof<'a>,
        scope: usize,
        evidence: Option<&[Witness]>,
        replacement: Option<Origin<'a>>,
    ) -> Result<Placement<'a>> {
        let visible = proof.visible_ids(scope, self.span)?;
        // Retained proof constructors need a whole source. A Wide clash
        // may have used just one clause and cannot license a discharge.
        let key = Key::of(self.target);
        let mut notices = proof.prior_notice(&visible, &key, self.span)?;
        if let Some(origin) = replacement {
            return Ok(Some((origin, notices)));
        }
        let reason_key = Key::of(self.reason);
        let direct = if matches!(self.citation, Citation::Local) {
            visible
                .iter()
                .find(|&&i| proof.facts[i].key == reason_key)
                .map(|&i| rows(&[i]))
        } else {
            None
        };
        let evidence = evidence.or(direct.as_deref());
        if let Some(origin) = self.block_exit(proof, scope, &visible, evidence)? {
            return Ok(Some((origin, notices)));
        }
        let mut site = Site {
            proof,
            scope,
            target: self.target,
            reason: self.reason,
            span: self.span,
            cited: evidence.unwrap_or_default(),
            unused: vec![],
            issue: &mut self.issue,
        };
        if !matches!(self.citation, Citation::Rule(_))
            && let Some(origin) = site.constructor(&visible, &mut notices, self.exhaustive)?
        {
            return Ok(Some((origin, notices)));
        }
        // R-STEPS-31. One propagation database for all written reasons.
        // A real discharge above has priority over an indirect proof.
        let origin = self.force(
            proof,
            scope,
            &visible,
            evidence,
            key == reason_key,
            &mut notices,
        )?;
        let origin = match origin {
            Some(origin) => Some(origin),
            None => self.cases(proof, scope, &visible, evidence)?,
        };
        Ok(origin.map(|origin| (origin, notices)))
    }

    fn force(
        &mut self,
        proof: &mut Proof<'a>,
        scope: usize,
        visible: &[usize],
        evidence: Option<&[Witness]>,
        identity: bool,
        notices: &mut Vec<Notice>,
    ) -> Result<Option<Origin<'a>>> {
        let discharge = evidence.filter(|ws| ws.iter().any(|w| !w.under.is_empty()));
        let supplied = discharge.is_some() || !matches!(self.citation, Citation::Local);
        if discharge.is_none()
            && !identity
            && let Some(report) = self.direct(proof, visible)?
        {
            if notices.is_empty() && !report.prior.is_empty() {
                notices.push(Notice::Already(report.prior));
            }
            return Ok(self.read(report.verdict, visible, None, &[]));
        }
        let extra = if identity {
            vec![]
        } else {
            proof.explicit_discharges(scope, self.reason, self.span)?
        };
        let additional: Vec<_> = extra.iter().map(|(f, _)| f).collect();
        let Views { formulas, sources } = Views::new(proof, visible);
        let Some(report) = wide::check(
            wide::Input {
                prefixes: &proof.wide_cache,
                scope,
                ids: &sources,
                rows: &formulas,
            },
            &additional,
            self.target,
            self.reason,
            supplied,
            &mut self.budget,
        ) else {
            return fail("unsupported", self.span.clone(), LIMIT);
        };

        if notices.is_empty() && !report.prior.is_empty() {
            notices.push(Notice::Already(source_ids(&sources, report.prior)));
        }
        if matches!(report.verdict, Verdict::Idle)
            && self.idle.is_none()
            && visible
                .iter()
                .any(|&i| !proof.facts[i].conditional() && proof.facts[i].formula == *self.target)
        {
            self.idle = Some(format!(
                "{} is already in scope. {} plays no part in reaching it.",
                self.target,
                self.label()
            ));
        }
        if matches!(report.verdict, Verdict::Stalled) {
            self.failure = Some(self.diagnose(&formulas));
        }
        // A completed marked proof is final. A second pass just to
        // prefer another display could exhaust the proof's work limit.
        let origin = self.read(report.verdict, &sources, discharge, &extra);
        Ok(origin)
    }

    fn label(&self) -> String {
        match &self.citation {
            Citation::Rule(rule) => rule.to_string(),
            Citation::Local => self.reason.to_string(),
        }
    }

    // Explain a failed direct application only after forcing has stalled.
    // This diagnostic never supplies evidence or chooses a placement.
    fn diagnose(&self, formulas: &[&Formula]) -> String {
        let label = self.label();
        let mut tail = self.reason;
        let mut missing = None;
        while let Formula::Implies(head, body) = tail {
            for part in head.parts() {
                if missing.is_none() && !formulas.iter().any(|f| f.same_key(part)) {
                    missing = Some(part);
                }
            }
            tail = body;
            if self.target.same_key(tail)
                && let Some(f) = missing
            {
                return format!("{label} needs {f}");
            }
        }
        if matches!(self.citation, Citation::Rule(_)) && !tail.same_key(self.target) {
            return format!(
                "{label} concludes {tail}. The available facts do not establish {} here.",
                self.target
            );
        }
        format!(
            "The available facts do not establish {} by {label} here.",
            self.target
        )
    }

    fn read(
        &mut self,
        result: Verdict,
        sources: &[usize],
        discharge: Option<&[Witness]>,
        extra: &[(Formula, Vec<Witness>)],
    ) -> Option<Origin<'a>> {
        let label = self.label();
        let target = self.target;
        match result {
            Verdict::Absent => None,
            Verdict::Idle => {
                self.idle
                    .get_or_insert_with(|| format!("{label} plays no part in reaching {target}."));
                None
            }
            Verdict::Stalled => None,
            Verdict::Proven { cited, partners } => {
                let cited = discharge
                    .map_or_else(|| rows(&source_ids(sources, cited)), <[Witness]>::to_vec);
                let mut seen = cited
                    .iter()
                    .filter(|w| w.under.is_empty())
                    .map(|w| w.id)
                    .collect::<BTreeSet<_>>();
                let partners = partners
                    .into_iter()
                    .filter_map(|i| {
                        if let Some(&id) = sources.get(i) {
                            seen.insert(id).then(|| rows(&[id]))
                        } else {
                            Some(extra[i - sources.len()].1.clone())
                        }
                    })
                    .collect();
                Some(match &self.citation {
                    Citation::Rule(reason) => Origin::Application {
                        reason: reason.clone(),
                        partners,
                    },
                    Citation::Local => Origin::Selected {
                        premise_rebinding: None,
                        reading: "wide",
                        citation: label,
                        cited,
                        partners,
                    },
                })
            }
        }
    }
}
