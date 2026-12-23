//! Join native specialization and instantiation records before proposing a use.
mod shape;
mod source;

use super::{
    BTreeSet, Candidate, Candidates, Document, Obligation, Search, terms::witnesses_after,
};
use crate::session::query::Query;
use serde_json::Value;
use shape::{Quantifier, Substitution, expression};
use source::Scope;

const MAX_EVENTS: usize = 256;
const MAX_BYTES: usize = 512 * 1024;
const MAX_ARITY: usize = 32;
const MAX_DEPTH: usize = 24;

pub(super) fn event(raw: &str) -> Option<(&str, &str)> {
    let (tag, data) = raw.split_once(' ')?;
    (matches!(tag, "specialize" | "requested") && data.starts_with('{')).then_some((tag, data))
}

pub(super) fn retain_specializations(
    events: &[String],
    candidates: &[Candidate],
    search: &mut Search,
) {
    // One specialization can support several requests. The trace retains it
    // whenever at least one checked source use still refers to it.
    let retained: BTreeSet<_> = candidates
        .iter()
        .flat_map(|candidate| &candidate.events)
        .filter(|&&index| event(&events[index]).is_some_and(|(tag, _)| tag == "specialize"))
        .collect();
    search
        .unused_events
        .retain(|record| !retained.contains(&record.index));
    search
        .untranslatable_events
        .retain(|record| !retained.contains(&record.index));
}

struct Specialization {
    index: usize,
    capture: Value,
    used: bool,
}

struct Join<'a> {
    scope: Scope<'a>,
    q: &'a Query,
    specializations: Vec<Specialization>,
}

struct UseMatch<'a> {
    position: usize,
    fact: &'a str,
    sorts: Vec<String>,
    args: Vec<String>,
}

pub(super) fn collect(
    events: &[String],
    q: &Query,
    doc: &Document,
    goal: &Obligation,
    hints: &mut Candidates<'_>,
    search: &mut Search,
) {
    if q.sort_offers.is_empty() {
        return;
    }
    let typed = || {
        events
            .iter()
            .enumerate()
            .filter_map(|(index, raw)| Some((index, event(raw)?)))
    };
    // An incomplete catalog could hide a second origin for the same instance.
    if events
        .iter()
        .any(|raw| raw == "truncated (observation_limit)")
    {
        search.untranslatable(typed().map(|(index, _)| index), "typed_event_limit");
        return;
    }
    let mut remaining = MAX_BYTES;
    if typed().enumerate().any(|(count, (_, (_, data)))| {
        remaining = remaining.saturating_sub(data.len());
        count >= MAX_EVENTS || remaining == 0
    }) {
        search.untranslatable(typed().map(|(index, _)| index), "typed_event_limit");
        return;
    }
    let mut join = Join {
        scope: Scope::new(doc, goal, &q.rigids),
        q,
        specializations: Vec::new(),
    };
    let mut requests = Vec::new();
    for (index, (tag, data)) in typed() {
        match serde_json::from_str(data) {
            Ok(capture) if tag == "specialize" => join.specializations.push(Specialization {
                index,
                capture,
                used: false,
            }),
            Ok(capture) => requests.push((index, capture)),
            Err(_) => search.untranslatable([index], "invalid_event"),
        }
    }
    for (index, capture) in requests {
        join.request(index, &capture, hints, search);
    }
    for spec in join.specializations.iter().filter(|spec| !spec.used) {
        search.untranslatable([spec.index], "specialization_without_supported_request");
    }
}

impl Join<'_> {
    fn request(
        &mut self,
        index: usize,
        capture: &Value,
        hints: &mut Candidates<'_>,
        search: &mut Search,
    ) {
        match self.supported(index, capture, hints) {
            Ok(UseMatch {
                position,
                fact,
                sorts,
                args,
            }) => {
                let spec = &mut self.specializations[position];
                spec.used = true;
                hints.typed_instance(fact, &sorts, &args, vec![spec.index, index], search);
            }
            Err(reason) => search.untranslatable([index], reason),
        }
    }

    fn unique(&self, index: usize, quantifier: &Value) -> Result<usize, &'static str> {
        let mut matches = self
            .specializations
            .iter()
            .enumerate()
            .filter(|(_, spec)| expression(&spec.capture["instance"]) == Some(quantifier));
        let (position, spec) = matches.next().ok_or("missing_specialization")?;
        if matches.next().is_some() {
            return Err("ambiguous_specialization");
        }
        if spec.index >= index {
            return Err("missing_specialization");
        }
        Ok(position)
    }

    fn supported<'a>(
        &self,
        index: usize,
        capture: &'a Value,
        hints: &Candidates<'_>,
    ) -> Result<UseMatch<'a>, &'static str> {
        let tree = expression(&capture["quantifier"]).ok_or("invalid_event")?;
        let quant = Quantifier::read(tree).ok_or("invalid_event")?;
        let fact = quant.qid().ok_or("sort_application_not_yet_supported")?;
        let formals = self
            .q
            .sort_offers
            .get(fact)
            .ok_or("sort_application_not_yet_supported")?;
        let formula = hints.sort_offer(fact).ok_or("fact_not_offered")?;
        let position = self.unique(index, tree)?;
        let spec = &self.specializations[position].capture;
        let substitution = Substitution::read(&spec["substitution"], formals)
            .ok_or("unsupported_sort_substitution")?;
        let original = expression(&spec["original"]).ok_or("invalid_event")?;
        if quant.tag != "forall" || !substitution.specializes(original, tree, MAX_DEPTH) {
            return Err("specialization_shape_changed");
        }
        let sorts = self
            .scope
            .actuals(formals, &substitution)
            .ok_or("unsupported_sort_substitution")?;
        let order = self.q.order.get(fact).ok_or("binder_order_unavailable")?;
        let args = self
            .scope
            .arguments(formula, &quant, order, &capture["arguments"], &sorts, fact)
            .ok_or("untranslatable_arguments")?;
        if witnesses_after(formula, args.len()) != Some(0) {
            return Err("unsupported_specialization");
        }
        Ok(UseMatch {
            position,
            fact,
            sorts,
            args,
        })
    }
}

#[cfg(test)]
mod tests;
