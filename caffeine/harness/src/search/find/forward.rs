//! Lines that one stated rule gives when it is read once, from facts
//! already there. What only follows once its own denial is supposed is
//! never a line. It becomes an arm that ends in `false`.
//! [DowlingGallier1984] W. F. Dowling and J. H. Gallier, Linear-time
//! algorithms for testing the satisfiability of propositional Horn
//! formulae (1984). Bottom-up derivation, but without their counters: each
//! round reads all rules, so that a cheaper reason can replace an old one.
use super::form::{F, Node};
use super::key::Key;
use super::state::{Fact, How, State, once};
use super::style::{Back, Rule, Rules};
use super::{Search, Stop};
use std::rc::Rc;

struct Read {
    form: F,
    how: How,
    from: Vec<Key>,
    cost: f64,
}

impl Search<'_, '_> {
    fn read(&self, state: &State, fact: &Fact) -> Vec<Read> {
        let forms = self.forms;
        let mut form = forms.plain(fact.form);
        if let Node::Not(inner) = forms.node(form)
            && let Node::And(parts) = forms.node(inner)
        {
            let sides: Vec<_> = parts.iter().map(|&f| forms.denied(f)).collect();
            form = forms.any(&sides);
        }
        match forms.node(form) {
            Node::Or(sides) => self.narrow(state, &sides).into_iter().collect(),
            Node::Implies(..) => self.apply(state, form).into_iter().collect(),
            Node::Iff(a, b) => {
                let ways = [(a, b), (b, a)];
                let ways = ways
                    .into_iter()
                    .filter_map(|(a, b)| self.exchange(state, a, b));
                ways.collect()
            }
            _ => vec![],
        }
    }

    // [DavisEtAl1962] one-literal clause rule: one side is left open, so it
    // holds. Adapted: a rule read backwards is the same step on its denial, and
    // each line keeps its rule and the facts it used. Where a rule read
    // backwards has more conditions open, they are denied together.
    fn narrow(&self, state: &State, sides: &[F]) -> Option<Read> {
        let values: Vec<_> = sides.iter().map(|&f| self.truth(state, f)).collect();
        let mut open = (0..sides.len()).filter(|&i| values[i].0.is_none());
        let left = open.next();
        if open.next().is_some() || values.iter().any(|(v, _)| *v == Some(true)) {
            return None;
        }
        let left = left.unwrap_or(sides.len() - 1);
        let others = values.into_iter().enumerate().filter(|(i, _)| *i != left);
        let from = once(others.flat_map(|(_, (_, keys))| keys));
        (!from.is_empty()).then(|| Read {
            form: sides[left],
            how: How::Narrowed,
            from,
            cost: 1.0,
        })
    }

    fn apply(&self, state: &State, form: F) -> Option<Read> {
        let (heads, result) = self.forms.conditions(form);
        let values: Vec<_> = heads.iter().map(|&f| self.truth(state, f)).collect();
        if values.iter().any(|(v, _)| *v == Some(false)) {
            return None;
        }
        let (value, against) = self.truth(state, result);
        let met = values.iter().filter(|(v, _)| *v == Some(true));
        let met = met.flat_map(|(_, keys)| keys.iter().copied());
        if values.iter().all(|(v, _)| v.is_some()) {
            return (value != Some(true)).then(|| Read {
                form: result,
                how: How::Forwards,
                from: once(met),
                cost: 1.0,
            });
        }
        let open = heads.iter().zip(&values).filter(|(_, (v, _))| v.is_none());
        let open: Vec<_> = open.map(|(&f, _)| f).collect();
        (value == Some(false)).then(|| Read {
            form: self.forms.denied(self.forms.all(&open)),
            how: How::Backwards,
            from: once(met.chain(against)),
            cost: 1.3,
        })
    }

    fn exchange(&self, state: &State, a: F, b: F) -> Option<Read> {
        let (known, from) = self.truth(state, a);
        let known = known?;
        (self.truth(state, b).0 != Some(known)).then(|| Read {
            form: if known { b } else { self.forms.denied(b) },
            how: How::Forwards,
            from,
            cost: 1.0,
        })
    }

    /// Whether a line may cite the rule itself instead of a statement of it.
    pub fn cited(&self, state: &State, rule: Key, how: &How) -> bool {
        let rule = &state.facts[rule];
        let plain = self.forms.plain(rule.form);
        let cited = match how {
            How::Forwards => self.style.forwards == Rule::Cited,
            How::Backwards => self.backwards(plain) == Back::Cited,
            _ => false,
        };
        cited
            && self.rules_at(state) == Rules::AtStep
            && matches!(rule.how, How::Given(_))
            && matches!(self.forms.node(plain), Node::Implies(..))
    }

    pub fn rules_at(&self, state: &State) -> Rules {
        match state.guard {
            Some(_) => self.style.rules_of_one_case,
            None => self.style.rules,
        }
    }

    pub fn backwards(&self, rule: F) -> Back {
        match self.forms.conditions(rule).0.len() {
            0 | 1 => self.style.backwards_single,
            _ => self.style.backwards,
        }
    }

    fn readable(&self, fact: &Fact) -> bool {
        match self.forms.node(fact.form) {
            Node::Or(_) | Node::Implies(..) | Node::Iff(..) => true,
            Node::True | Node::Atom(..) | Node::Equal(..) => false,
            _ => !matches!(fact.how, How::Part),
        }
    }

    fn take(&self, state: &mut State, key: Key, fact: &Fact, mut read: Read) -> bool {
        let mut rule = key;
        // Applying a rule and then dropping sides of its "or" is one thought.
        if matches!((&read.how, &fact.how), (How::Narrowed, How::Forwards))
            && read.from.iter().all(|key| fact.from.contains(key))
            && let Some(first) = fact.rule
        {
            (rule, read.from, read.how) = (first, fact.from.clone(), How::Forwards);
        }
        let stated = if self.cited(state, rule, &read.how) {
            0.0
        } else {
            state.facts[rule].cost
        };
        let cost = read.cost + stated + state.cost(&read.from) + 0.2 * read.from.len() as f64;
        self.add(
            state,
            Fact::new(read.form, read.how, Some(rule), read.from, cost),
        )
    }

    /// Read every rule once. With `apart`, none sees what another gave.
    pub fn step(&self, state: &mut State, apart: bool) -> Result<bool, Stop> {
        let rows: Vec<(Key, Rc<Fact>)> = state.facts.list();
        let rows: Vec<_> = rows.into_iter().filter(|(_, f)| self.readable(f)).collect();
        self.spend(1 + rows.len())?;
        let mut changed = false;
        let mut early = vec![];
        if apart {
            early.extend(rows.iter().map(|(_, fact)| self.read(state, fact)));
        }
        let mut early = early.into_iter();
        for (key, fact) in &rows {
            let reads = early.next().unwrap_or_else(|| self.read(state, fact));
            for read in reads {
                changed |= self.take(state, *key, fact, read);
                if state.clash.is_some() {
                    return Ok(true);
                }
            }
        }
        // The rules that a form opens are read before equal terms are.
        if self.look(state)? || state.clash.is_some() {
            return Ok(true);
        }
        Ok(self.swap(state)? || changed)
    }

    pub fn saturate(&self, state: &mut State) -> Result<(), Stop> {
        for _ in 0..60 {
            if state.clash.is_some() || !self.step(state, false)? {
                break;
            }
        }
        Ok(())
    }
}
