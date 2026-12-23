use super::super::bindings::symbol;
use super::{BTreeSet, Candidate, Candidates, Group, Search, witness_sorts_after};
use crate::session::encode::source_term;

pub(super) struct Witness {
    pub(super) name: String,
    /// None means an existing source use introduced this name.
    proposed: Option<String>,
}

impl Candidates<'_> {
    pub(super) fn fresh_names(&mut self, sorts: &[&str]) -> Vec<String> {
        sorts
            .iter()
            .map(|sort| {
                let name = fresh_witness(&mut self.taken);
                self.witness_pool
                    .entry((*sort).into())
                    .or_default()
                    .push(name.clone());
                name
            })
            .collect()
    }

    pub fn skolems(&mut self, groups: Vec<Group<'_, '_>>, search: &mut Search) {
        let mut seen = BTreeSet::new();
        let mut ambiguous = BTreeSet::new();
        for id in groups
            .iter()
            .flat_map(|group| &group.terms)
            .filter_map(|term| symbol(term))
        {
            if !seen.insert(id) || self.taken.contains(source_term(id)) {
                ambiguous.insert(id);
            }
        }
        for group in groups {
            let ids = group
                .terms
                .iter()
                .map(|term| symbol(term))
                .collect::<Option<Vec<_>>>();
            match ids {
                Some(ids) if ids.iter().all(|id| !ambiguous.contains(id)) => {
                    self.link(group.fact, ids, group.events, search);
                }
                _ => search.untranslatable(group.events, "ambiguous_witness"),
            }
        }
    }

    fn link(&mut self, fact: &str, ids: Vec<&str>, events: Vec<usize>, search: &mut Search) {
        let Some(sorts) = self
            .fact(fact)
            .and_then(|formula| witness_sorts_after(formula, 0))
            .filter(|sorts| sorts.len() == ids.len())
        else {
            search.untranslatable(events, "witness_instance_unavailable");
            return;
        };
        let mut submitted = self
            .uses
            .iter()
            .filter(|u| u.name == fact && u.args.is_empty());
        let existing = submitted.next();
        if submitted.next().is_some()
            || existing.is_some_and(|item| item.witnesses.len() != ids.len())
        {
            search.untranslatable(events, "ambiguous_witness");
            return;
        }
        let (names, proposed) = if let Some(item) = existing {
            self.instances.insert((fact.into(), vec![]));
            search.unused(events, "already_submitted");
            (item.witnesses.clone(), None)
        } else if self.reserve(fact, &[], &events, search) {
            let names = self.fresh_names(&sorts);
            self.add(fact, &[], &names, events);
            (
                names,
                self.lines.last().map(|candidate| candidate.line.clone()),
            )
        } else {
            return;
        };
        for (solver, name) in ids.into_iter().zip(names) {
            self.witnesses.insert(
                solver.into(),
                Witness {
                    name,
                    proposed: proposed.clone(),
                },
            );
        }
    }

    pub fn aliases(&self, retained: &[Candidate]) -> Vec<String> {
        self.witnesses
            .iter()
            .filter_map(|(solver, proof)| {
                let role = match &proof.proposed {
                    None => "source witness",
                    Some(line) if retained.iter().any(|item| &item.line == line) => {
                        "proposed witness"
                    }
                    _ => return None,
                };
                Some(format!("{solver} ↦ {} · {role}", proof.name))
            })
            .collect()
    }
}

fn fresh_witness(taken: &mut BTreeSet<String>) -> String {
    for i in 0.. {
        let name = if i < 26 {
            format!("x{}", char::from(b'a' + i as u8))
        } else {
            format!("w{i}")
        };
        if taken.insert(name.clone()) {
            return name;
        }
    }
    unreachable!()
}
