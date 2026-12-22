//! Trace each attempted family without changing its search allowance.
use super::{Budget, Call, Kind, Layer, Miss, Problem, Trace, phase_ranks};
use serde_json::json;

pub(super) fn rank(
    calls: &[Call],
    residual: &[usize],
    count: usize,
    trace: &Trace,
    phase: &str,
) -> Option<Vec<u32>> {
    let step = trace.start(
        "measure_family",
        json!({
            "family":"rank","phase":phase,"residual_calls":residual.len(),
        }),
    );
    let result = phase_ranks(calls, residual, count);
    step.finish(
        if result.is_some() { "ok" } else { "rejected" },
        json!({"ranks":result,"reason":result.is_none().then_some("cycle")}),
    );
    result
}

impl Problem<'_> {
    pub(super) fn try_family(
        &self,
        kind: Kind,
        residual: &[usize],
        budget: &mut Budget,
        presentation: &mut Budget,
        trace: &Trace,
    ) -> Result<Option<Layer>, Miss> {
        let family = match kind {
            Kind::Param => "parameter",
            Kind::Max => "max",
            Kind::Min => "min",
            Kind::Multiset => "multiset",
        };
        let step = trace.start(
            "measure_family",
            json!({
                "family":family,"residual_calls":residual.len(),
                "work_remaining":budget.remaining,"presentation_remaining":presentation.remaining,
            }),
        );
        let (spent, focused) = (budget.spent, presentation.spent);
        let candidate = match kind {
            Kind::Multiset => self.multiset(residual, budget),
            _ => self.cover(residual, kind, budget),
        };
        let result = candidate
            .map(|masks| self.focus_candidate(kind, residual, masks, presentation))
            .transpose();
        let (outcome, reason, later) = match &result {
            Ok(Some((_, later))) => ("ok", None, Some(later.len())),
            Ok(None) if budget.remaining.is_none() => ("exhausted", Some("work_limit"), None),
            Ok(None) => ("rejected", Some("incompatible"), None),
            Err(miss) => (miss.outcome(), Some(miss.reason()), None),
        };
        step.cost(
            json!({"units":budget.spent - spent,"presentation_units":presentation.spent - focused}),
        );
        step.finish(outcome, json!({
            "reason":reason,"remaining_calls":later,"presentation_exhausted":presentation.remaining.is_none(),
        }));
        result
    }

    fn focus_candidate(
        &self,
        kind: Kind,
        residual: &[usize],
        masks: Vec<u64>,
        presentation: &mut Budget,
    ) -> Result<Layer, Miss> {
        let levels = self.levels(kind, &masks);
        let later = self
            .remaining(residual, &levels)
            .ok_or(Miss::InvalidProposal)?;
        if let Some(focus) = self.focused(residual, &masks, presentation) {
            let shorter = self.levels(kind, &focus);
            if self.remaining(residual, &shorter).as_ref() == Some(&later) {
                return Ok((shorter, later));
            }
        }
        Ok((levels, later))
    }
}

impl Miss {
    pub(super) fn outcome(&self) -> &'static str {
        match self {
            Self::Exhausted => "exhausted",
            _ => "rejected",
        }
    }

    pub(super) fn reason(&self) -> &'static str {
        match self {
            Self::InvalidInput => "unsupported_shape_or_limit",
            Self::Exhausted => "work_limit",
            Self::Incompatible => "incompatible",
            Self::InvalidProposal => "invalid_proposal",
        }
    }
}
