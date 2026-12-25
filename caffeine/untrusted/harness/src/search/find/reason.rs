//! Say how one line follows: what comes before it, and what it cites.
use super::form::{F, Node};
use super::key::Key;
use super::page::{Cite, Kind, Line, Row};
use super::state::{Fact, How, State};
use super::style::{Back, Narrowed, Rules};
use super::write::{Page, Writer};

impl Writer<'_, '_, '_> {
    /// Write what the fact rests on. Then say how it follows.
    pub(super) fn reason(
        &mut self,
        state: &State,
        fact: &Fact,
        page: &mut Page,
    ) -> (Kind, Vec<Cite>) {
        let from = &fact.from;
        let mut cites = vec![];
        let kind = match &fact.how {
            How::Narrowed => {
                let rule = fact.rule.expect("an or");
                // The "or" comes first. It announces the plan.
                self.fact(state, rule, page);
                self.facts(state, from, page);
                let or = Cite::Fact(state.facts[rule].form);
                let others = Cite::Fact(self.all(state, from));
                cites = match self.search.style.narrowed {
                    Narrowed::Or => vec![or, others],
                    Narrowed::Exclusions => vec![others, or],
                };
                Kind::Narrowed
            }
            How::Forwards | How::Backwards => return self.applied(state, fact, page),
            How::Cover { rules, cases } => {
                self.facts(state, fact.rule.as_slice(), page);
                self.facts(state, from, page);
                self.facts(state, rules, page);
                self.name_cases(state, rules, cases, page);
                cites.push(Cite::Fact(self.search.forms.any(cases)));
                let clear =
                    fact.rule.is_some() || !from.is_empty() || self.search.plainly_complete(cases);
                Kind::Cover { clear }
            }
            How::Refuted { rules, on, .. } => {
                self.derived(state, from, page);
                self.facts(state, rules, page);
                self.facts(state, from, page);
                cites.push(Cite::Clash(*on));
                Kind::Refuted
            }
            How::Equal { by } => {
                self.derived(state, from, page);
                self.facts(state, from, page);
                cites = self.equations(state, fact, by);
                Kind::Equal
            }
            _ => unreachable!("written before"),
        };
        (kind, cites)
    }

    fn applied(&mut self, state: &State, fact: &Fact, page: &mut Page) -> (Kind, Vec<Cite>) {
        let (rule, from) = (fact.rule.expect("a rule"), &fact.from);
        let kind = match fact.how {
            How::Backwards => Kind::Backwards,
            _ => Kind::Forwards,
        };
        self.derived(state, from, page);
        let stated = self.done.contains(&rule);
        if !stated && !from.is_empty() && self.search.cited(state, rule, &fact.how) {
            self.facts(state, from, page);
            let How::Given(rule) = &state.facts[rule].how else {
                unreachable!("only a given rule is cited")
            };
            return (kind, vec![Cite::Rule(rule.clone())]);
        }
        if self.search.rules_at(state) == Rules::First {
            self.facts(state, from, page);
        }
        self.rule_for(state, fact, page);
        self.facts(state, from, page);
        let mut cites: Vec<_> = from
            .iter()
            .map(|&key| Cite::Fact(state.facts[key].form))
            .collect();
        if cites.is_empty() {
            let plain = self.search.forms.plain(state.facts[rule].form);
            if let Node::Implies(..) = self.search.forms.node(plain) {
                let heads = self.search.forms.conditions(plain).0;
                let heads = self.search.forms.all(&heads);
                cites.push(Cite::Fact(self.search.forms.not(heads)));
            }
        } else {
            cites.insert(0, Cite::Fact(self.all(state, from)));
        }
        (kind, cites)
    }

    /// `P implies R` for a use of `(P or Q) implies R` where P is known.
    pub(super) fn as_used(&self, state: &State, fact: &Fact) -> Option<F> {
        let forms = self.search.forms;
        let key = fact.rule?;
        let How::Given(_) = state.facts[key].how else {
            return None;
        };
        let plain = forms.plain(state.facts[key].form);
        let (heads, result) = forms.conditions(plain);
        if self.done.contains(&key) || !forms.same(result, fact.form) {
            return None;
        }
        let met = |&head: &F| match (forms.node(head), &self.search.truth(state, head).1[..]) {
            (Node::Or(sides), [only]) => {
                let side = sides.iter().find(|&&side| forms.key(side) == *only);
                side.copied().unwrap_or(head)
            }
            _ => head,
        };
        let used: Vec<_> = heads.iter().map(met).collect();
        (used != heads).then(|| forms.implies(forms.all(&used), fact.form))
    }

    /// State the rule of a line in the form that the line uses.
    pub(super) fn rule_for(&mut self, state: &State, fact: &Fact, page: &mut Page) {
        let key = fact.rule.expect("a rule");
        let used = match fact.how {
            How::Backwards => self.turned(state, key, fact),
            _ => self.as_used(state, fact),
        };
        let (Some(form), How::Given(rule)) = (used, &state.facts[key].how) else {
            return self.fact(state, key, page);
        };
        if self.done.insert(self.search.forms.key(form)) {
            let line = Line::new(form, vec![Cite::Rule(rule.clone())], Kind::Turned);
            self.put(page, state, line, &[]);
        }
    }

    /// The rule in the direction that a backwards line uses it.
    fn turned(&self, state: &State, rule: Key, fact: &Fact) -> Option<F> {
        let forms = self.search.forms;
        let plain = forms.plain(state.facts[rule].form);
        // The words of the rule, not those of the facts that meet it.
        let (heads, result) = forms.conditions(plain);
        let met = heads.into_iter().filter(|&f| self.search.holds(state, f));
        let heads: Vec<_> = met.chain([forms.denied(result)]).collect();
        let turned = forms.implies(forms.all(&heads), fact.form);
        let fits = self.search.backwards(plain) == Back::Turned && forms.same(turned, plain);
        (fits && !self.done.contains(&rule)).then_some(turned)
    }

    fn name_cases(&self, state: &State, rules: &[Key], cases: &[F], page: &mut Page) {
        let forms = self.search.forms;
        let heads: Vec<_> = rules
            .iter()
            .filter_map(
                |&key| match forms.node(forms.plain(state.facts[key].form)) {
                    Node::Implies(a, _) => Some(forms.key(a)),
                    _ => None,
                },
            )
            .collect();
        let given = |&key: &Key| matches!(state.facts[key].how, How::Given(_));
        if self.search.style.assumed_cases
            && rules.iter().all(given)
            && cases.iter().all(|&f| heads.contains(&forms.key(f)))
        {
            page.rows.extend(cases.iter().map(|&form| Row::Assume {
                form,
                hidden: false,
            }));
        }
    }

    /// Assumed equations are named before general ones.
    fn equations(&self, state: &State, fact: &Fact, by: &[Key]) -> Vec<Cite> {
        let forms = self.search.forms;
        let general = |key: Key| {
            matches!(
                state.facts[key].how,
                How::Given(_) | How::Had { whole: true, .. }
            )
        };
        let own: Vec<_> = by.iter().copied().filter(|&key| !general(key)).collect();
        let others = fact.from.iter().copied();
        let others: Vec<_> = others.filter(|key| !by.contains(key)).collect();
        let mut cites = vec![];
        let from = others.first().map(|key| state.facts[*key].form);
        if others.len() < 2 && self.search.in_two_places(from, fact.form) {
            cites.push(self.all(state, by));
        }
        if others.len() == 2 {
            cites.push(self.all(state, &others));
        } else if forms.sides(fact.form).is_some() && own.len() > 1 {
            cites.push(self.all(state, &own));
        }
        let last = own.last().or(by.last());
        cites.extend(last.map(|&key| state.facts[key].form));
        cites.extend(fact.from.iter().map(|&key| state.facts[key].form));
        cites.push(self.all(state, &fact.from));
        cites.into_iter().map(Cite::Fact).collect()
    }
}
