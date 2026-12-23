use super::{
    Allowed, BTreeMap, BTreeSet, Document, Obligation, SExpr, Search, Slot, Use,
    bindings::Group,
    terms::{Terms, fresh_application, leading_sorts, witness_sorts_after, witnesses_after},
};
use caffeine_kernel::syntax::{Applied, DeclKind, Expr};

mod equations;
mod witnesses;
use witnesses::Witness;

const MAX_CANDIDATES: usize = 96;

pub(super) struct Candidate {
    pub fact: String,
    pub line: String,
    pub prerequisites: Vec<String>,
    pub events: Vec<usize>,
    // Speculative source tuples can draw on events that were not translated directly.
    pub inferred_events: Vec<usize>,
    pub source: &'static str,
}

pub(super) struct Candidates<'a> {
    goal: &'a Obligation,
    uses: Vec<&'a Use>,
    allowed: BTreeSet<&'a str>,
    constructors: BTreeSet<&'a str>,
    taken: BTreeSet<String>,
    witnesses: BTreeMap<String, Witness>,
    witness_pool: BTreeMap<String, Vec<String>>,
    instances: BTreeSet<(String, Vec<String>)>,
    pub lines: Vec<Candidate>,
}

impl<'a> Candidates<'a> {
    pub fn new(
        goal: &'a Obligation,
        doc: &'a Document,
        slot: &Slot,
        allowed: &'a Allowed,
        uses: Vec<&'a Use>,
    ) -> Self {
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
        let constructors = doc
            .decls
            .iter()
            .filter_map(|decl| match &decl.kind {
                DeclKind::Data(constructors) => Some(constructors),
                _ => None,
            })
            .flatten()
            .map(|ctor| ctor.name.as_str())
            .collect();
        let mut witness_pool = BTreeMap::<String, Vec<String>>::new();
        for name in uses.iter().flat_map(|item| &item.witnesses) {
            if let Some(sort) = goal.locals.get(name) {
                witness_pool
                    .entry(sort.clone())
                    .or_default()
                    .push(name.clone());
            }
        }
        Self {
            goal,
            uses,
            allowed,
            constructors,
            taken,
            witnesses: BTreeMap::new(),
            witness_pool,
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

    pub(super) fn sort_offer(&self, name: &str) -> Option<&'a Expr> {
        if self.allowed.contains(name) && !self.goal.hypotheses.contains_key(name) {
            self.goal.globals.get(name)
        } else {
            None
        }
    }

    pub(super) fn typed_instance(
        &mut self,
        fact: &str,
        sorts: &[String],
        args: &[String],
        events: Vec<usize>,
        search: &mut Search,
    ) {
        let name = Applied::key(fact, sorts);
        if self.reserve(&name, args, &events, search) {
            self.lines.push(Candidate {
                fact: fact.into(),
                line: equations::application(&name, args),
                prerequisites: vec![],
                events,
                inferred_events: vec![],
                source: "solver",
            });
        }
    }

    pub fn instance(
        &mut self,
        fact: &str,
        terms: &[&SExpr<'_>],
        events: Vec<usize>,
        search: &mut Search,
    ) {
        let Some(args) = self.translate(terms) else {
            search.untranslatable(events, "untranslatable_arguments");
            return;
        };
        self.specialize(fact, &args, events, search);
    }

    fn terms<'t>(&'t self) -> Terms<'t, impl Fn(&str) -> Option<&'t str> + 't> {
        Terms::new(self.goal, &self.constructors, |name| {
            self.witnesses.get(name).map(|w| w.name.as_str())
        })
    }

    pub fn translate(&self, terms: &[&SExpr<'_>]) -> Option<Vec<String>> {
        self.terms().arguments(terms)
    }

    pub fn specialize(
        &mut self,
        fact: &str,
        args: &[String],
        events: Vec<usize>,
        search: &mut Search,
    ) {
        let Some(sorts) = self
            .fact(fact)
            .and_then(|formula| witness_sorts_after(formula, args.len()))
        else {
            search.untranslatable(events, "unsupported_specialization");
            return;
        };
        if self.reserve(fact, args, &events, search) {
            // An observed outer instantiation may leave a supported existential
            // in the source. Introduce fresh source names without claiming any
            // link to solver-generated terms absent from the Skolem trace.
            let names = self.fresh_names(&sorts);
            self.add(fact, args, &names, events);
        }
    }

    pub fn choices(&self, fact: &str, terms: &[&SExpr<'_>]) -> Option<Vec<Vec<String>>> {
        let sorts = leading_sorts(self.fact(fact)?);
        if sorts.len() != terms.len() {
            return None;
        }
        let reader = self.terms();
        terms
            .iter()
            .zip(sorts)
            .map(|(term, sort)| {
                if let Some(text) = reader.term(term) {
                    if reader.known_sort(term).is_some_and(|known| known != sort) {
                        return None;
                    }
                    return Some(vec![text]);
                }
                if fresh_application(term).is_some_and(|name| {
                    !self.goal.signatures.contains_key(name) && !self.goal.locals.contains_key(name)
                }) {
                    self.witness_pool.get(sort).cloned()
                } else {
                    None
                }
            })
            .collect()
    }

    pub fn substitutions(&mut self, groups: Vec<Group<'_, '_>>, search: &mut Search) {
        for group in groups {
            self.instance(group.fact, &group.terms, group.events, search);
        }
    }

    pub fn ground_facts(
        &mut self,
        sort_offers: &BTreeMap<String, Vec<String>>,
        search: &mut Search,
    ) {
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
            if !sort_offers.contains_key(fact)
                && !self
                    .uses
                    .iter()
                    .any(|item| item.name == fact && item.args.is_empty())
                && self
                    .fact(fact)
                    .is_some_and(|formula| witnesses_after(formula, 0) == Some(0))
                && self.reserve(fact, &[], &[], search)
            {
                self.add(fact, &[], &[], vec![]);
            }
        }
    }

    fn reserve(
        &mut self,
        fact: &str,
        args: &[String],
        events: &[usize],
        search: &mut Search,
    ) -> bool {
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

    fn add(&mut self, fact: &str, args: &[String], names: &[String], events: Vec<usize>) {
        let mut line = equations::canonical(self.goal, &self.constructors, fact, args)
            .unwrap_or_else(|| equations::application(fact, args));
        if !names.is_empty() {
            line.push_str(&format!(" with {}", names.join(", ")));
        }
        self.lines.push(Candidate {
            prerequisites: vec![],
            fact: fact.into(),
            line,
            source: if events.is_empty() {
                "ground"
            } else {
                "solver"
            },
            events,
            inferred_events: vec![],
        });
    }
}
