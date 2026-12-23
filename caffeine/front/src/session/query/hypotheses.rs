use super::{
    BTreeSet, Document, Expr, Obligation, Origin, Param, Query, align_binders, binders,
    pattern::Arm, patterns,
};
use caffeine_kernel::syntax::{BranchTest, ProofKind};

pub(super) struct CaseScope<'a> {
    pub(super) order: Vec<&'a str>,
    labels: Vec<&'a String>,
    pub(super) arm: Option<Arm<'a>>,
    match_arm: Option<usize>,
}

impl<'a> CaseScope<'a> {
    pub(super) fn read(
        goal: &Obligation,
        params: &'a [Param],
        requires: &'a [(String, Expr)],
        proof: &'a ProofKind,
    ) -> Self {
        let mut case_scope = Self {
            order: params.iter().map(|p| p.name.as_str()).collect(),
            labels: requires.iter().map(|(n, _)| n).collect(),
            arm: None,
            match_arm: match proof {
                ProofKind::Guarded {
                    test: BranchTest::Match { patterns, .. },
                    ..
                } => patterns
                    .iter()
                    .position(|(name, _)| Some(name) == goal.case.as_ref()),
                _ => None,
            },
        };
        if let ProofKind::Induction { var, cases, .. } | ProofKind::Match { var, cases, .. } = proof
            && let Some(case) = cases
                .iter()
                .find(|c| Some(&c.constructor) == goal.case.as_ref())
            && let Some(scrutinee) = params.iter().find(|param| param.name == *var)
        {
            case_scope.arm = Some(Arm { scrutinee, case });
            case_scope
                .order
                .extend(case.fields.iter().map(String::as_str));
            case_scope.labels.extend(&case.hypotheses);
        }
        case_scope
    }
}

impl Query {
    pub(super) fn hypotheses(
        &mut self,
        doc: &Document,
        goal: &Obligation,
        requires: &[(String, Expr)],
        scope: CaseScope<'_>,
    ) -> Result<(), String> {
        let mut extra = goal.hypotheses.keys().collect::<Vec<_>>();
        extra.sort_unstable_by_key(|name| {
            guard_index(name).map_or((name.as_str(), 0), |index| ("$guard.", index))
        });
        let mut seen = BTreeSet::new();
        for n in scope.labels.iter().copied().chain(extra) {
            if let Some(expr) = goal.hypotheses.get(n)
                && seen.insert(n)
            {
                let source = hypothesis_binders(requires, n, expr);
                let key = format!("{}/{n}", goal.theorem);
                let label = if n.starts_with('$') { "" } else { n };
                let origin = hypothesis_origin(doc, n, goal, &scope);
                let groups = patterns(doc, &key, expr, goal, scope.arm, &self.schemes)?;
                self.assert(origin, label, &source, &groups, expr)?;
            }
        }
        Ok(())
    }
}

fn guard_index(name: &str) -> Option<usize> {
    name.strip_prefix("$guard.")?.parse().ok()
}

fn hypothesis_origin(
    doc: &Document,
    name: &str,
    goal: &Obligation,
    scope: &CaseScope<'_>,
) -> Origin {
    // These keys are scope-local ordinals emitted by the kernel's checkpoint
    // replay. Match the same ordinal in the parser's corresponding scope.
    for (prefix, kind, case) in [
        ("$check.", "Checked statement", goal.case.as_deref()),
        ("$prefix.", "Shared checked statement", None),
    ] {
        if let Some((index, number)) = name
            .strip_prefix(prefix)
            .and_then(|s| s.parse::<usize>().ok())
            .and_then(|index| Some((index, index.checked_add(1)?)))
        {
            return Origin {
                label: format!("{kind} {number}"),
                span: doc.checkpoint_span(&goal.theorem, case, index),
            };
        }
    }
    if let (Some(index), Some(arm)) = (guard_index(name), goal.case.as_deref()) {
        if let Some(branch) = scope.match_arm {
            return if index == 0 {
                Origin {
                    label: format!("Constructor · {arm}"),
                    span: doc.arm_span(&goal.theorem, &[branch]),
                }
            } else {
                Origin {
                    label: format!("Checked comparison · {arm}"),
                    span: doc.guard_span(&goal.theorem, 0),
                }
            };
        }
        return Origin {
            label: if matches!(arm, "if" | "else") {
                format!("Branch guard · {arm}")
            } else {
                format!("Branch guard {} · {arm}", index + 1)
            },
            // An ordered case carries one row per tested condition in source
            // order. Negated and positive rows point to the same condition.
            span: doc.guard_span(&goal.theorem, index),
        };
    }
    let label = if name.starts_with('$') {
        "Unlabelled premise".to_owned()
    } else if scope
        .arm
        .is_some_and(|arm| arm.case.hypotheses.iter().any(|label| label == name))
    {
        format!("Induction hypothesis {name}")
    } else {
        format!("Premise {name}")
    };
    Origin {
        label,
        span: doc.premise_span(&goal.theorem, name),
    }
}

fn hypothesis_binders(requires: &[(String, Expr)], name: &str, expr: &Expr) -> Vec<Param> {
    let source = requires
        .iter()
        .find(|(key, _)| key == name)
        .map(|(_, expr)| binders(expr))
        .unwrap_or_else(|| {
            requires
                .iter()
                .flat_map(|(_, expr)| binders(expr))
                .collect()
        });
    // A normalized substitution can introduce or duplicate binders. In a
    // different-length sequence the source position is not a naming hint.
    align_binders(source, expr)
}
