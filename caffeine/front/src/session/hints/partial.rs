use super::{BTreeMap, Candidates, Evidence, Kind, Search, terms::leading_sorts};

const MAX_FRAGMENTS: usize = 32;
const MAX_TUPLE_TRIALS: usize = 24;

pub(super) fn requested(hints: &mut Candidates<'_>, trace: &[Evidence<'_>], search: &mut Search) {
    let mut fragments = BTreeMap::<&str, Vec<&Evidence<'_>>>::new();
    let mut unresolved = Vec::new();
    for item in trace.iter().filter(|item| item.kind == Kind::Requested) {
        let total = hints
            .fact(item.fact)
            .map_or(0, |fact| leading_sorts(fact).len());
        let arity = item.terms.len();
        if arity > 0 && arity < total {
            search.untranslatable([item.index], "partial_instantiation");
            let entries = fragments.entry(item.fact).or_default();
            if entries.len() < MAX_FRAGMENTS && !entries.iter().any(|row| row.terms == item.terms) {
                entries.push(item);
            }
        } else if arity != total {
            search.untranslatable([item.index], "unsupported_specialization");
        } else {
            let terms = item.terms.iter().collect::<Vec<_>>();
            if let Some(args) = hints.translate(&terms) {
                hints.specialize(item.fact, arity, &args, vec![item.index], search);
            } else {
                unresolved.push(item);
            }
        }
    }
    for item in unresolved {
        let terms = item.terms.iter().collect::<Vec<_>>();
        if let Some(choices) = hints.choices(item.fact, &terms) {
            search.untranslatable([item.index], "unlinked_solver_term");
            try_choices(hints, item.fact, choices, search);
        } else {
            search.untranslatable([item.index], "untranslatable_arguments");
        }
    }
    for (fact, items) in fragments {
        pair(hints, fact, &items, search);
    }
}

// Adjacent quantifier groups can generate separate requests with one qid.
// A pair is a candidate source tuple, without a claim that Z3 joined it.
fn pair(hints: &mut Candidates<'_>, fact: &str, items: &[&Evidence<'_>], search: &mut Search) {
    let total = hints.fact(fact).map_or(0, |fact| leading_sorts(fact).len());
    let mut tried = 0;
    for prefix in items {
        for suffix in items {
            if prefix.index == suffix.index || prefix.terms.len() + suffix.terms.len() != total {
                continue;
            }
            let terms = prefix.terms.iter().chain(&suffix.terms).collect::<Vec<_>>();
            if let Some(choices) = hints.choices(fact, &terms) {
                try_choices(hints, fact, choices, search);
                tried += 1;
                if tried == MAX_TUPLE_TRIALS {
                    return;
                }
            }
        }
    }
}

fn try_choices(
    hints: &mut Candidates<'_>,
    fact: &str,
    choices: Vec<Vec<String>>,
    search: &mut Search,
) {
    let arity = choices.len();
    let mut tuples = vec![String::new()];
    for alternatives in choices {
        tuples = tuples
            .into_iter()
            .flat_map(|prefix| {
                alternatives.iter().map(move |arg| {
                    if prefix.is_empty() {
                        arg.clone()
                    } else {
                        format!("{prefix}, {arg}")
                    }
                })
            })
            .take(MAX_TUPLE_TRIALS)
            .collect();
    }
    for args in tuples {
        hints.specialize(fact, arity, &args, vec![], search);
    }
}
