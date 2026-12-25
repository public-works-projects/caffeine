//! R-STEPS-28. Check every destination against one frozen prefix.
//! Only the placement layer interprets evidence IDs as actual binders.
mod blocks;
mod cover;
use super::judge::LINE;
use super::special::Site;
use super::*;
use crate::core::{Answer, Core, Reason, Verdict};
use crate::key::Key;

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
    work: usize,
    leaves: Vec<usize>,
    answers: Vec<Answer>,
    exhaustive: bool,
    issue: Option<String>,
    failure: Option<String>,
    idle: Option<String>,
}

// R-STEPS-30. A split true by form needs no proof by discharge.
// Never cite its own arm as the major premise via the identity A → A.
// An actual earlier split row remains eligible for direct citation.
fn split_by_form(reason: &Formula, work: &mut usize, span: &Span) -> Result<bool> {
    if !matches!(reason, Formula::Or(_)) {
        return Ok(false);
    }
    Core::follows(&[], reason, work).or_else(|_| fail("unsupported", span.clone(), LIMIT))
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
        let mut work = LINE;
        let openings = local && self.scopes.len() > 1;
        // Copying a known formula never needs case elimination.
        // Keep exact witnesses ahead of potentially large distribution.
        let exhaustive =
            openings && !target.same_key(&reason) && split_by_form(&reason, &mut work, span)?;
        let ids = if openings && !exhaustive {
            self.cited(&reason, span)?
        } else {
            vec![None; self.scopes.len()]
        };
        let leaves = self.leaves();
        let source = match citation {
            Citation::Rule(_) => Reason::Rule(&reason),
            Citation::Local => Reason::Local(&reason),
        };
        let Ok(answers) = self.judge(&leaves, &target, source, &mut work) else {
            return fail("unsupported", span.clone(), LIMIT);
        };
        let mut line = LineCheck {
            target: &target,
            reason: &reason,
            citation,
            span,
            work,
            leaves,
            answers,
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
        self.charge(LINE - line.work, span)?;
        if plans.is_empty() {
            let message = line
                .idle
                .or(diagnostic)
                .or(line.failure)
                .or(line.issue)
                .unwrap_or_else(|| format!("Still need {reason} before using it"));
            return fail("open", span.clone(), message);
        }
        let rule = matches!(line.citation, Citation::Rule(_)).then(|| reason.clone());
        self.publish(&target, rule.as_ref(), span, plans)
    }

    // Commit only after every incomparable placement has been checked.
    fn publish(
        &mut self,
        target: &Formula<'a>,
        rule: Option<&Formula<'a>>,
        span: &Span,
        plans: Vec<(usize, Origin<'a>, Vec<Notice>)>,
    ) -> Result<()> {
        for (scope, origin, notices) in plans {
            let before = self.facts.len();
            self.record(scope, target.clone(), origin, span)?;
            if let Some(row) = self.facts.get_mut(before) {
                row.notices = notices;
                row.rule = rule.cloned();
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
        if let Some(origin) = self.block_exit(proof, scope, evidence)? {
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
        // A real discharge above has priority over an indirect proof.
        let origin = match self.forced(proof, scope, &visible, &mut notices) {
            Some(origin) => Some(origin),
            None => self.cases(proof, scope, evidence)?,
        };
        Ok(origin.map(|origin| (origin, notices)))
    }

    // The judge has answered for every open path. This scope takes the
    // line if it is the outermost place of one of them.
    fn forced(
        &mut self,
        proof: &Proof<'a>,
        scope: usize,
        visible: &[usize],
        notices: &mut Vec<Notice>,
    ) -> Option<Origin<'a>> {
        for at in 0..self.leaves.len() {
            if !proof.ancestor(scope, self.leaves[at]) {
                continue;
            }
            match &self.answers[at].verdict {
                Verdict::Proven {
                    place,
                    cited,
                    partners,
                } if *place == scope => {
                    if notices.is_empty() && !self.answers[at].prior.is_empty() {
                        let prior = proof.witnesses(scope, &self.answers[at].prior);
                        notices.push(Notice::Already(ids(&prior)));
                    }
                    let cited = proof.witnesses(scope, cited);
                    let partners = proof.witnesses(scope, partners);
                    return Some(self.origin(cited, partners));
                }
                Verdict::Idle { place } if *place == scope => self.report_idle(proof, visible),
                Verdict::Stalled if self.leaves[at] == scope => {
                    self.failure = Some(self.diagnose(proof, visible));
                }
                _ => {}
            }
        }
        None
    }

    fn report_idle(&mut self, proof: &Proof<'a>, visible: &[usize]) {
        let known = visible
            .iter()
            .map(|&id| &proof.facts[id])
            .any(|f| !f.conditional() && f.formula == *self.target);
        let (label, target) = (self.label(), self.target);
        self.idle.get_or_insert_with(|| {
            if known {
                format!("{target} is already in scope. {label} plays no part in reaching it.")
            } else {
                format!("{label} plays no part in reaching {target}.")
            }
        });
    }

    fn origin(&self, cited: Vec<Witness>, partners: Vec<Witness>) -> Origin<'a> {
        let partners = partners.into_iter().map(|w| vec![w]).collect();
        match &self.citation {
            Citation::Rule(reason) => Origin::Application {
                reason: reason.clone(),
                partners,
            },
            Citation::Local => Origin::Selected {
                premise_rebinding: None,
                reading: "wide",
                citation: self.label(),
                cited,
                partners,
            },
        }
    }

    fn label(&self) -> String {
        match &self.citation {
            Citation::Rule(rule) => rule.to_string(),
            Citation::Local => self.reason.to_string(),
        }
    }

    // Explain a failed direct application only after forcing has stalled.
    // This diagnostic never supplies evidence or chooses a placement.
    fn diagnose(&self, proof: &Proof<'a>, visible: &[usize]) -> String {
        let formulas: Vec<_> = visible
            .iter()
            .flat_map(|&id| proof.facts[id].views())
            .collect();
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
}
