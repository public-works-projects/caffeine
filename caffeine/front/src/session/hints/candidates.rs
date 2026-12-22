use super::{
    Allowed, BTreeMap, BTreeSet, Obligation, SExpr, Search, Slot, Use,
    bindings::{Group, symbol},
    terms::{Terms, witnesses_after},
};
use caffeine_kernel::syntax::Expr;

const MAX_CANDIDATES: usize = 96;

pub(super) struct Candidate {
    pub fact: String,
    pub line: String,
    pub events: Vec<usize>,
}

struct Witness {
    name: String,
    /// None means an existing source use introduced this name.
    proposed: Option<String>,
}

pub(super) struct Candidates<'a> {
    goal: &'a Obligation,
    uses: &'a [Use],
    allowed: BTreeSet<&'a str>,
    taken: BTreeSet<String>,
    witnesses: BTreeMap<String, Witness>,
    instances: BTreeSet<(String, String)>,
    pub lines: Vec<Candidate>,
}

impl<'a> Candidates<'a> {
    pub fn new(goal: &'a Obligation, slot: &Slot, allowed: &'a Allowed, uses: &'a [Use]) -> Self {
        let allowed = slot
            .allows
            .iter()
            .filter_map(|(_, name)| allowed.get(name))
            .flatten()
            .map(String::as_str)
            .collect();
        let mut taken = goal.reserved.clone();
        taken.extend(goal.locals.keys().cloned());
        taken.extend(uses.iter().flat_map(|item| item.witnesses.iter().cloned()));
        Self {
            goal,
            uses,
            allowed,
            taken,
            witnesses: BTreeMap::new(),
            instances: BTreeSet::new(),
            lines: Vec::new(),
        }
    }

    pub fn fact(&self, name: &str) -> Option<&'a Expr> {
        if name.starts_with('$') {
            return None;
        }
        self.goal.hypotheses.get(name).or_else(|| {
            self.allowed
                .contains(name)
                .then(|| self.goal.globals.get(name))
                .flatten()
        })
    }

    pub fn instance(
        &mut self,
        fact: &str,
        terms: &[&SExpr<'_>],
        events: Vec<usize>,
        search: &mut Search,
    ) {
        let Some(count) = self
            .fact(fact)
            .and_then(|formula| witnesses_after(formula, terms.len()))
        else {
            search.untranslatable(events, "unsupported_specialization");
            return;
        };
        let Some(args) = Terms::new(self.goal, |name| {
            self.witnesses.get(name).map(|w| w.name.as_str())
        })
        .arguments(terms) else {
            search.untranslatable(events, "untranslatable_arguments");
            return;
        };
        if self.reserve(fact, &args, &events, search) {
            // An observed outer instantiation may leave a supported existential
            // in the source. Introduce fresh source names without claiming any
            // link to solver-generated terms absent from the Skolem trace.
            let names = (0..count)
                .map(|_| fresh_witness(&mut self.taken))
                .collect::<Vec<_>>();
            self.add(fact, &args, &names, events);
        }
    }

    pub fn substitutions(&mut self, groups: Vec<Group<'_, '_>>, search: &mut Search) {
        for group in groups {
            self.instance(group.fact, &group.terms, group.events, search);
        }
    }

    pub fn ground_facts(&mut self, search: &mut Search) {
        let names = self
            .goal
            .hypotheses
            .keys()
            .map(String::as_str)
            .chain(self.allowed.clone());
        for fact in names {
            if self.lines.len() >= MAX_CANDIDATES {
                break;
            }
            if !self
                .uses
                .iter()
                .any(|item| item.name == fact && item.args.is_empty())
                && self
                    .fact(fact)
                    .is_some_and(|formula| witnesses_after(formula, 0) == Some(0))
                && self.reserve(fact, "", &[], search)
            {
                self.add(fact, "", &[], vec![]);
            }
        }
    }

    fn reserve(&mut self, fact: &str, args: &str, events: &[usize], search: &mut Search) -> bool {
        let key = (fact.to_owned(), args.to_owned());
        let reason = if self.instances.contains(&key) {
            "duplicate"
        } else if self.lines.len() >= MAX_CANDIDATES {
            "candidate_limit"
        } else {
            self.instances.insert(key);
            return true;
        };
        search.unused(events.iter().copied(), reason);
        false
    }

    fn add(&mut self, fact: &str, args: &str, names: &[String], events: Vec<usize>) {
        let mut line = format!("use {fact}");
        if !args.is_empty() {
            line.push_str(&format!("({args})"));
        }
        if !names.is_empty() {
            line.push_str(&format!(" with {}", names.join(", ")));
        }
        self.lines.push(Candidate {
            fact: fact.into(),
            line,
            events,
        });
    }

    pub fn skolems(&mut self, groups: Vec<Group<'_, '_>>, search: &mut Search) {
        let mut seen = BTreeSet::new();
        let mut ambiguous = BTreeSet::new();
        for id in groups
            .iter()
            .flat_map(|group| &group.terms)
            .filter_map(|term| symbol(term))
        {
            if !seen.insert(id) || self.taken.contains(id) {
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
        if self
            .fact(fact)
            .and_then(|formula| witnesses_after(formula, 0))
            != Some(ids.len())
        {
            search.untranslatable(events, "witness_instance_unavailable");
            return;
        }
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
            self.instances.insert((fact.into(), String::new()));
            search.unused(events, "already_submitted");
            (item.witnesses.clone(), None)
        } else if self.reserve(fact, "", &events, search) {
            let names = ids
                .iter()
                .map(|_| fresh_witness(&mut self.taken))
                .collect::<Vec<_>>();
            self.add(fact, "", &names, events);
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
