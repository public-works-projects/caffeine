//! R-STEPS-28. Put one written line to the judge and record its answer. The
//! judge alone accepts it. This layer names the evidence with its actual
//! binders and explains a refusal.
mod cover;
mod narrow;
use super::judge::LINE;
use super::*;
use caffeine_language::key::Key;
use caffeine_propagator::{Answer, Core, Cover, Reason, Verdict};
use std::rc::Rc;

const LIMIT: &str =
    "Too much work for one step. State an intermediate result or divide the formula.";

#[derive(Clone)]
pub(super) enum Citation<'a> {
    Rule(Term<'a>),
    /// What is defined, at these values.
    Definition(Term<'a>),
    /// The statement itself at smaller values, and what it says there.
    Own(Term<'a>, Formula<'a>),
    /// A rule of arithmetic, as the author wrote its reason.
    Numbers(String),
    Local,
}

impl Citation<'_> {
    // What the judge is asked, if this is what the citation says.
    fn asks<'p, 'a>(
        &self,
        written: &'p Formula<'a>,
        defined: bool,
        says: &'p Formula<'a>,
    ) -> Reason<'p, 'a> {
        let known = matches!(self, Self::Local);
        match (known, defined) {
            (_, true) => Reason::Defined {
                says,
                written,
                known,
            },
            (true, false) => Reason::Local(says),
            (false, false) => Reason::Rule(says),
        }
    }
}

// The open ends that were asked about, and the answer for each.
type Answers = (Vec<usize>, Vec<Answer>);
type Placed<'a> = (usize, Origin<'a>, Vec<Notice>);

struct LineCheck<'p, 'a> {
    target: &'p Formula<'a>,
    reason: &'p Formula<'a>,
    // What the definitions of its predicates say.
    says: Option<&'p Formula<'a>>,
    citation: Citation<'a>,
    span: &'p Span,
}

impl<'a> Proof<'a> {
    pub(super) fn select(
        &mut self,
        target: Formula<'a>,
        reason: Formula<'a>,
        says: Option<Formula<'a>>,
        citation: Citation<'a>,
        span: &Span,
    ) -> Result<()> {
        let said = says.as_ref().unwrap_or(&reason);
        let asked = |said| citation.asks(&reason, says.is_some(), said);
        let mut work = LINE;
        let narrow = match (&citation, &says) {
            (Citation::Local, None) => None,
            _ => self.narrow(said, &target, &mut work),
        };
        let some = narrow.as_ref().and_then(|narrow| {
            let found = self.ask_paths(&target, asked(narrow), true, &mut work);
            found.ok()
        });
        self.charge(LINE - work, span)?;
        // Then the whole can add nothing.
        let outermost = |answer: &Answer| {
            matches!(answer.verdict,
            Verdict::Proven { place, .. } if place == self.active)
        };
        let enough = some
            .as_ref()
            .is_some_and(|some| some.1.iter().all(outermost));
        let found = match enough {
            true => None,
            false => self.ask_whole(&target, asked(said), span)?,
        };
        let shown = |some: &(_, Vec<Answer>)| {
            let mut answers = some.1.iter();
            answers.any(|answer| matches!(answer.verdict, Verdict::Proven { .. }))
        };
        let Some((leaves, answers)) = found.or_else(|| some.filter(shown)) else {
            let known = self.visible_ids(self.active, span)?;
            let known: Vec<_> = known
                .iter()
                .flat_map(|&id| self.facts[id].views())
                .collect();
            let more = match &citation {
                Citation::Local => None,
                _ => lacking(&self.forms, &known, said, &target),
            };
            let limit = Self::limit(&self.core, LIMIT);
            let message = more.map_or(limit.to_string(), |more| {
                format!("{limit} Perhaps {more} is missing: state it first.")
            });
            return fail("unsupported", span.clone(), message);
        };
        let line = LineCheck {
            target: &target,
            reason: &reason,
            says: says.as_ref(),
            citation,
            span,
        };
        let plans = self.placements(&line, &leaves, &answers)?;
        if plans.is_empty() {
            let message = line.refusal(self, &leaves, &answers)?;
            return fail("open", span.clone(), message);
        }
        let rule = match (&line.citation, line.says) {
            (_, Some(says)) => Some(says.clone()),
            (Citation::Local, None) => None,
            _ => Some(reason.clone()),
        };
        self.publish(&line, rule.as_ref(), plans)
    }

    // Ask with all that the citation says. None if that is too much work.
    fn ask_whole(
        &mut self,
        target: &Formula<'a>,
        source: Reason<'_, 'a>,
        span: &Span,
    ) -> Result<Option<Answers>> {
        // Long written-out values have many parts, and each line asks of every
        // part whether the citation gives it. So ask in brief first, without
        // that. If that passed over something, a longer look could still place
        // the line further out.
        let (mut work, before) = (LINE, self.work);
        let mut found = self.ask_paths(target, source, true, &mut work);
        let outermost = |answer: &Answer| match answer.verdict {
            Verdict::Proven { place, .. } => place == self.active,
            _ => true,
        };
        let is_final = |found: &Answers| found.1.iter().all(outermost);
        if self.core.passed_over() && !found.as_ref().is_ok_and(is_final) {
            // The longer look does all of that again, so only it is paid. If
            // it is too much, what the brief one found still counts.
            let brief = before - std::mem::replace(&mut self.work, before);
            let mut left = LINE;
            let full = self.ask_paths(target, source, false, &mut left);
            if full.is_ok() {
                (found, work) = (full, left);
            } else {
                self.charge(LINE + brief, span)?;
            }
        }
        if found.is_ok() {
            self.charge(LINE - work, span)?;
        }
        Ok(found.ok())
    }

    // The outermost scope on each path that takes the line.
    fn placements(
        &mut self,
        line: &LineCheck<'_, 'a>,
        leaves: &[usize],
        answers: &[Answer],
    ) -> Result<Vec<Placed<'a>>> {
        let mut covered = vec![false; self.scopes.len()];
        let mut plans = vec![];
        for scope in 0..self.scopes.len() {
            if self.scopes[scope].frame != self.active {
                continue;
            }
            if self.scopes[scope].parent.is_some_and(|p| covered[p]) {
                covered[scope] = true;
                continue;
            }
            let mut taken = leaves.iter().zip(answers);
            let taken = taken.find(|(leaf, answer)| {
                self.ancestor(scope, **leaf)
                    && matches!(answer.verdict, Verdict::Proven { place, .. } if place == scope)
            });
            if let Some((_, answer)) = taken {
                covered[scope] = true;
                plans.push(line.placed(self, scope, answer)?);
            }
        }
        Ok(plans)
    }

    // Commit only after every incomparable placement has been checked.
    fn publish(
        &mut self,
        line: &LineCheck<'_, 'a>,
        rule: Option<&Formula<'a>>,
        plans: Vec<Placed<'a>>,
    ) -> Result<()> {
        for placed in plans {
            let said = self.said(line, &placed);
            let (scope, origin, notices) = placed;
            let before = self.facts.len();
            self.record(scope, line.target.clone(), origin, line.span)?;
            if let Some(row) = self.facts.get_mut(before) {
                row.notices = notices;
                row.rule = rule.cloned();
                row.said = said;
            }
        }
        Ok(())
    }

    // A reason true by its form needs no row, so the judge names none. The
    // reader still wants to see the line or the block that says it.
    fn said(&mut self, line: &LineCheck<'_, 'a>, placed: &Placed<'a>) -> Option<usize> {
        let (
            scope,
            Origin::Selected {
                cited, partners, ..
            },
            _,
        ) = placed
        else {
            return None;
        };
        if !cited.is_empty() || !partners.is_empty() {
            return None;
        }
        // For display, so it costs the proof nothing and cannot stop it.
        let work = self.work;
        let said = self.row_for(*scope, &Key::of(line.reason), line.span);
        self.work = work;
        said.ok().flatten()
    }

    pub(super) fn prior_notice(
        &mut self,
        scope: usize,
        key: &Key<'a>,
        span: &Span,
    ) -> Result<Vec<Notice>> {
        if let Some(id) = self.row_for(scope, key, span)? {
            return Ok(vec![Notice::Already(vec![id])]);
        }
        let Key::And(parts) = key else {
            return Ok(vec![]);
        };
        let mut ids = BTreeSet::new();
        for part in parts {
            let Some(id) = self.row_for(scope, part, span)? else {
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
                return fail("unsupported", span.clone(), TOO_MUCH);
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

impl<'a> LineCheck<'_, 'a> {
    fn placed(&self, proof: &mut Proof<'a>, scope: usize, answer: &Answer) -> Result<Placed<'a>> {
        proof.charge(1 + self.target.to_string().len(), self.span)?;
        let mut notices = proof.prior_notice(scope, &Key::of(self.target), self.span)?;
        if notices.is_empty() && !answer.prior.is_empty() {
            let prior = proof.witnesses(scope, &answer.prior);
            notices.push(Notice::Already(ids(&prior)));
        }
        let Verdict::Proven {
            cited,
            partners,
            approval,
            ..
        } = &answer.verdict
        else {
            unreachable!("only a proven line is placed");
        };
        let cited = proof.witnesses(scope, cited);
        if let Some(cover) = &answer.cover {
            let partners = proof.arms(scope, cover);
            notices.extend(self.idle_split(proof, cover, &partners, !notices.is_empty())?);
            return Ok((
                scope,
                self.origin("cover", (cited, partners), *approval),
                notices,
            ));
        }
        let partners = proof.witnesses(scope, partners).into_iter();
        let partners = partners.map(|w| vec![w]).collect();
        Ok((
            scope,
            self.origin("wide", (cited, partners), *approval),
            notices,
        ))
    }

    // Why no open path took the line.
    fn refusal(
        &self,
        proof: &mut Proof<'a>,
        leaves: &[usize],
        answers: &[Answer],
    ) -> Result<String> {
        let mut failure = None;
        for (&leaf, answer) in leaves.iter().zip(answers) {
            if let Verdict::Idle { place } = answer.verdict {
                return self.idle(proof, place);
            }
            let split = matches!(
                (&self.citation, self.reason),
                (Citation::Local, Formula::Or(_))
            );
            if let Some(cover) = &answer.cover {
                failure = Some(self.missing_case(proof, leaf, cover));
            } else if answer.verdict == Verdict::Stalled {
                let visible = proof.visible_ids(leaf, self.span)?;
                failure = Some(self.diagnose(proof, &visible));
            } else if split && failure.is_none() {
                failure = Some(format!(
                    "Could not establish that {} covers every case here. \
                     Prove the disjunction first or split the proof explicitly.",
                    self.label()
                ));
            }
        }
        Ok(failure.unwrap_or_else(|| format!("Still need {} before using it", self.reason)))
    }

    fn idle(&self, proof: &mut Proof<'a>, scope: usize) -> Result<String> {
        let rows = proof.rows_with(scope, &Key::of(self.target), self.span)?;
        let mut rows = rows.iter().map(|&id| &proof.facts[id]);
        let known = rows.any(|f| !f.conditional() && f.formula == *self.target);
        let (label, target) = (self.label(), self.target);
        Ok(match known {
            true => {
                format!("{target} is already in scope. {label} plays no part in reaching it.")
            }
            false => format!("{label} plays no part in reaching {target}."),
        })
    }

    fn origin(
        &self,
        reading: &'static str,
        (cited, partners): (Vec<Witness>, Vec<Vec<Witness>>),
        approval: Approval,
    ) -> Origin<'a> {
        match &self.citation {
            Citation::Rule(reason) | Citation::Definition(reason) | Citation::Own(reason, _) => {
                let known = cited.into_iter().map(|row| vec![row]);
                Origin::Application {
                    reason: reason.clone(),
                    partners: known.chain(partners).collect(),
                    approval,
                }
            }
            Citation::Local | Citation::Numbers(_) => Origin::Selected {
                reading: match self.citation {
                    Citation::Numbers(_) => "calculation",
                    _ => reading,
                },
                citation: self.label(),
                cited,
                partners,
                approval,
            },
        }
    }

    fn label(&self) -> String {
        match &self.citation {
            Citation::Rule(rule) | Citation::Definition(rule) | Citation::Own(rule, _) => {
                rule.to_string()
            }
            Citation::Numbers(label) => label.clone(),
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
        let instance = match (&self.citation, self.says) {
            (Citation::Own(_, says), _) => says,
            (Citation::Definition(_), Some(says)) => says,
            _ => self.reason,
        };
        let known: Vec<_> = formulas.iter().flat_map(|f| f.parts()).collect();
        if !matches!(self.citation, Citation::Local)
            && let Some(part) = silent(&proof.forms, &known, instance)
        {
            return format!("{label} says nothing here: it is only for {part}");
        }
        if let Some(part) = lacking(&proof.forms, &formulas, instance, self.target) {
            return match self.citation {
                Citation::Numbers(_) => format!("`{part}` is not known here"),
                _ => format!("{label} needs {part}"),
            };
        }
        if let Citation::Definition(_) = self.citation {
            let known = formulas.iter().any(|f| f.same_key(self.reason));
            let (target, hint) = (self.target, proof.forms.hint(self.target));
            return match (self.says, known) {
                (None, _) => {
                    format!("The definition alone does not give {target} by `{label}`{hint}")
                }
                (Some(_), true) => {
                    format!("`{label}` and its definition do not give {target}{hint}")
                }
                (Some(_), false) => format!(
                    "`{label}` is not known here, and its definition alone does not give {target}{hint}"
                ),
            };
        }
        let mut tail = match &self.citation {
            Citation::Own(_, says) => says,
            _ => self.reason,
        };
        while let Formula::Implies(_, body) = tail {
            tail = body;
        }
        let rule = matches!(self.citation, Citation::Rule(_) | Citation::Own(..));
        if rule && !tail.same_key(self.target) {
            return format!(
                "{label} concludes {tail}. The available facts do not establish {} here.{}",
                self.target,
                proof.forms.hint(self.target).trim_start_matches('.')
            );
        }
        format!(
            "The available facts do not establish {} by {label} here.{}",
            self.target,
            proof.forms.hint(self.target).trim_start_matches('.')
        )
    }
}

// The first condition that is not known, on the way to what is wanted. Of
// several ways it is the one that lacks the least.
fn lacking<'a>(
    forms: &Rc<Forms<'a>>,
    known: &[&Formula<'a>],
    says: &Formula<'a>,
    target: &Formula<'a>,
) -> Option<Formula<'a>> {
    fn ways<'f, 'a>(
        says: &'f Formula<'a>,
        target: &Formula<'a>,
        way: &mut Vec<&'f Formula<'a>>,
        found: &mut Vec<Vec<&'f Formula<'a>>>,
    ) {
        if says.same_key(target) {
            return found.push(way.clone());
        }
        match says {
            Formula::And(parts) => parts.iter().for_each(|part| ways(part, target, way, found)),
            Formula::Implies(head, body) => {
                let before = way.len();
                way.extend(head.parts());
                ways(body, target, way, found);
                way.truncate(before);
            }
            _ => (),
        }
    }
    let mut found = vec![];
    ways(says, target, &mut vec![], &mut found);
    let stands = |part: &Formula<'a>| known.iter().any(|fact| fact.same_key(part));
    let lacks = |way: &Vec<&Formula<'a>>| way.iter().filter(|part| !stands(part)).count();
    let way = found.into_iter().min_by_key(lacks)?;
    // It may follow from what is known. This only words a refusal.
    let mut work = LINE / 8;
    let mut follows = |part: &Formula<'a>| Core::follows(forms, known, part, &mut work);
    let part = way
        .into_iter()
        .find(|part| !stands(part) && !follows(part).unwrap_or(false));
    // A heading is shown by its form alone.
    let part = part?.clone();
    if let Formula::Atomic(Atom::Equal(value, whole)) = &part
        && let Some(form) = forms.of(whole)
        && Forms::whole(form, value) == *whole
    {
        return Some(Formula::Atomic(Atom::Is(value.clone(), whole.clone())));
    }
    Some(part)
}

// The condition that surely fails, if what is cited says nothing in this case.
fn silent<'a>(
    forms: &Forms<'a>,
    known: &[&Formula<'a>],
    says: &Formula<'a>,
) -> Option<Formula<'a>> {
    use Formula::{And, Atomic, Implies, Not};
    let form = |term: &Term<'a>| forms.of(term).map(|form| form.name.clone());
    let fails = |part: &Formula<'a>| {
        let denied = |fact: &&Formula<'a>| match (part, fact) {
            (Not(one), fact) if **one == **fact => true,
            (one, Not(fact)) => *one == **fact,
            _ => false,
        };
        if known.iter().any(denied) {
            return Some(part.clone());
        }
        // A heading asks for a form too.
        let Atomic(Atom::Is(value, whole) | Atom::Equal(value, whole)) = part else {
            return None;
        };
        let wanted = form(whole)?;
        let own = known.iter().filter_map(|fact| match fact {
            Atomic(Atom::Is(one, whole) | Atom::Equal(one, whole)) if one == value => form(whole),
            _ => None,
        });
        let mut own = own.chain(form(value));
        let other = own.any(|own| own != wanted);
        other.then(|| Atomic(Atom::Is(value.clone(), whole.clone())))
    };
    match says {
        Implies(head, body) => {
            let mut parts = head.parts().into_iter();
            parts.find_map(fails).or_else(|| silent(forms, known, body))
        }
        And(parts) => {
            let all: Option<Vec<_>> = parts
                .iter()
                .map(|part| silent(forms, known, part))
                .collect();
            all?.into_iter().next()
        }
        _ => None,
    }
}
