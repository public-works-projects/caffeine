use super::{CheckedEquation, Definition};
use crate::core::{Kind, Term};
use crate::syntax::{Error, Measure, Pos};
use crate::termination::{Relation, decreases};
use std::collections::BTreeMap;

struct Call<'a> {
    callee: usize,
    equation: &'a CheckedEquation,
    arguments: &'a [Term],
}

struct Comparison {
    caller: usize,
    callee: usize,
    relation: Relation,
    pos: Pos,
}

pub(super) fn validate(definitions: &[Definition<'_>]) -> Result<(), Error> {
    let heads = definitions
        .iter()
        .enumerate()
        .map(|(i, d)| (d.name, i))
        .collect();
    let calls: Vec<_> = definitions
        .iter()
        .map(|d| collect_calls(d, &heads))
        .collect();
    let edges: Vec<_> = calls
        .iter()
        .map(|entries| entries.iter().map(|c| c.callee).collect())
        .collect();
    let component = component_indices(&edges);
    let mut comparisons = Vec::new();
    for (caller, occurrences) in calls.iter().enumerate() {
        for call in occurrences {
            if component[caller] == component[call.callee] {
                comparisons.push(compare_call(definitions, caller, call)?);
            }
        }
    }
    validate_decreases(definitions, &comparisons)
}

fn collect_calls<'a>(
    definition: &'a Definition<'_>,
    heads: &BTreeMap<&str, usize>,
) -> Vec<Call<'a>> {
    let mut calls = Vec::new();
    for equation in &definition.equations {
        let mut pending = vec![&equation.rhs];
        while let Some(term) = pending.pop() {
            match term.kind() {
                Kind::App(name, arguments) => {
                    if let Some(&callee) = heads.get(name.as_str()) {
                        calls.push(Call {
                            callee,
                            equation,
                            arguments,
                        });
                    }
                    pending.extend(arguments.iter().rev());
                }
                Kind::Eq(a, b) | Kind::Imp(a, b) | Kind::Or(a, b) => pending.extend([b, a]),
                Kind::Forall(_, body) => pending.push(body),
                Kind::Local(_) | Kind::Bound(_) | Kind::False => {}
            }
        }
    }
    calls
}

fn compare_call(
    definitions: &[Definition<'_>],
    caller: usize,
    call: &Call<'_>,
) -> Result<Comparison, Error> {
    let before = &definitions[caller];
    let after = &definitions[call.callee];
    let pos = call.equation.pos;
    let slot = |d: &Definition<'_>| {
        d.measure.ok_or_else(|| {
            pos.error(format!(
                "recursive definition `{}` must match on a datatype argument",
                d.name
            ))
        })
    };
    // The checked LHS is the current branch's parameter substitution. The
    // selected root is a constructor and its fields are distinct Core locals.
    let Kind::App(_, parameters) = call.equation.lhs.kind() else {
        unreachable!("a structural definition has an application on the left")
    };
    let parent = &parameters[slot(before)?];
    let argument = &call.arguments[slot(after)?];
    let relation = if parent == argument {
        Relation::Same
    } else if argument.local_name().is_some()
        && matches!(parent.kind(), Kind::App(_, fields) if fields.contains(argument))
    {
        Relation::Smaller
    } else {
        Relation::Unknown
    };
    Ok(Comparison {
        caller,
        callee: call.callee,
        relation,
        pos,
    })
}

fn component_indices(edges: &[Vec<usize>]) -> Vec<usize> {
    let mut indices = vec![0; edges.len()];
    for (index, group) in crate::components(edges).into_iter().enumerate() {
        for member in group {
            indices[member] = index;
        }
    }
    indices
}

fn validate_decreases(
    definitions: &[Definition<'_>],
    comparisons: &[Comparison],
) -> Result<(), Error> {
    // Removing strict calls leaves only possible phase changes. Distinct
    // residual components have decreasing indices in dependency order.
    let mut same = vec![Vec::new(); definitions.len()];
    for cmp in comparisons {
        if cmp.relation == Relation::Same {
            same[cmp.caller].push(cmp.callee);
        }
    }
    let phases = component_indices(&same);
    for cmp in comparisons {
        let phase = |owner| -> Result<Measure, Error> {
            // Only the single selected position participates in this view.
            let mut measure = Measure::single(0);
            measure.rank = u32::try_from(phases[owner])
                .map_err(|_| cmp.pos.error("too many definition phases"))?;
            Ok(measure)
        };
        if !decreases(
            &phase(cmp.caller)?,
            &phase(cmp.callee)?,
            &[vec![cmp.relation]],
        ) {
            let (caller, callee) = (definitions[cmp.caller].name, definitions[cmp.callee].name);
            if cmp.relation == Relation::Same {
                return Err(cmp.pos.error(format!(
                    "recursive call from `{caller}` to `{callee}` lies on a nondecreasing cycle and needs an immediate recursive child or a strictly decreasing phase"
                )));
            }
            return Err(cmp.pos.error(format!(
                "recursive call from `{caller}` to `{callee}` needs an immediate recursive child or the same argument on a strictly decreasing phase"
            )));
        }
    }
    Ok(())
}
