//! From Z3's requests to instances of the rules as they are written. Z3
//! works on a simplified rule: it drops a parameter that a condition
//! `y = f(x)` fixes, and one that nothing mentions. Both are filled in
//! again here. A constant that Z3 made up becomes a term one can write.
//! Local derivation: the same removal is repeated on the written rule. It
//! need not agree with what Z3 did, because the filled-in instance is an
//! ordinary instance and the checker judges it.
use super::super::query::{INVENTED, Names};
use super::form::{F, Forms, Node, T};
use crate::trace::Trace;
use caffeine_view::inspection::{Prefix, Spec, Term, Word};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

#[derive(Clone)]
pub(super) struct Instance {
    pub form: F,
    /// As it follows `by`: `step(f(a))`.
    pub reason: String,
    pub rule: String,
    pub args: Vec<T>,
    pub observed: Value,
    pub offer: usize,
}

#[derive(Default, Clone)]
pub(super) struct Links {
    pub rows: Vec<Rc<Instance>>,
    pub skipped: bool,
    pub limited: bool,
}

type Map<'a> = BTreeMap<&'a str, T>;

fn invented(t: &Term<Word>) -> bool {
    t.name.text() == INVENTED || t.args.iter().flatten().any(invented)
}

pub(super) struct Linker<'l, 'a> {
    pub scope: &'l Prefix<'a>,
    pub names: &'l Names<'a>,
    pub forms: &'l Forms<'a>,
}

/// Rows after which no more pairs of terms are formed.
const PAIRED: usize = 60;
/// Bounds the text of all reasons, since a long argument can be missing
/// from the formula it was used for.
const TEXT_BYTES: usize = 4 * 1024 * 1024;

impl<'a> Linker<'_, 'a> {
    pub fn collect(&self, events: &[String], trace: &Trace) -> Links {
        let mut links = Links::default();
        let mut seen = BTreeSet::new();
        let mut fuel = 65536;
        let mut bytes = TEXT_BYTES;
        // Of a rule that says that a function is one-to-one Z3 makes one of
        // its own without a name. It is asked for the terms, not for pairs.
        let mut unnamed: Vec<(usize, Term<'a, Word<'a>>)> = vec![];
        for (offer, rule) in self.scope.rules.iter().enumerate() {
            if rule.params.is_empty() {
                links.rows.push(Rc::new(Instance {
                    form: self.forms.read(&rule.statement),
                    reason: rule.name.into(),
                    rule: rule.name.into(),
                    args: vec![],
                    observed: Value::Null,
                    offer,
                }));
            }
        }
        for (i, event) in events.iter().enumerate() {
            // What says how a shared part is read is no rule of the page.
            if !event.starts_with("requested ") || event.starts_with("requested (d") {
                continue;
            }
            if let Some((id, args)) = self.names.called(self.scope, event)
                && id == "anonymous"
                && let [term] = &args[..]
            {
                unnamed.push((i, term.clone()));
                continue;
            }
            let step = trace.start("instance", json!({"event":i}));
            match self.instance(event, i, &mut fuel) {
                Some(row) => {
                    step.finish("linked", row.observed.clone());
                    if !seen.insert(row.reason.clone()) {
                        continue;
                    }
                    match bytes.checked_sub(row.reason.len()) {
                        Some(left) => bytes = left,
                        None => fuel = 0,
                    }
                    let anywhere = self.anywhere(&row, &mut fuel);
                    links.rows.push(Rc::new(row));
                    if let Some(row) = anywhere.filter(|row| seen.insert(row.reason.clone())) {
                        links.rows.push(Rc::new(row));
                    }
                }
                None => {
                    links.skipped = true;
                    step.finish("skipped", json!({"remaining_nodes":fuel}));
                }
            }
            if fuel == 0 {
                links.limited = true;
                break;
            }
        }
        self.of_values(&mut fuel, &mut seen, &mut links.rows);
        self.unasked(&mut fuel, &mut seen, &mut links.rows);
        links.skipped |= !unnamed.is_empty() && !self.pairs(&unnamed, &mut fuel, &mut links.rows);
        links
    }

    /// A rule such as `not x = y` or `x = y or C` has nothing left to fill in
    /// once `y` is taken for `x`, so Z3 never asks for it.
    fn unasked(&self, fuel: &mut usize, seen: &mut BTreeSet<String>, rows: &mut Vec<Rc<Instance>>) {
        for (offer, rule) in self.scope.rules.iter().enumerate() {
            if rule.params.is_empty() {
                continue;
            }
            for (_, gone) in self
                .simplified(rule)
                .iter()
                .filter(|(left, _)| left.is_empty())
            {
                let args = self.restored(rule, &[], gone, &[]);
                let row = args.and_then(|args| self.written(offer, args, Value::Null, fuel));
                if let Some(row) = row
                    && seen.insert(row.reason.clone())
                {
                    rows.push(Rc::new(row));
                }
            }
        }
    }

    /// The rules `f(x) = f(y) implies x = y` for each two of these terms.
    fn pairs(
        &self,
        terms: &[(usize, Term<'a, Word<'a>>)],
        fuel: &mut usize,
        rows: &mut Vec<Rc<Instance>>,
    ) -> bool {
        let rules = self.scope.rules.iter().enumerate();
        let rules: Vec<_> = rules.filter(|(_, rule)| self.one_to_one(rule)).collect();
        for &(offer, _) in &rules {
            for (i, (_, s)) in terms.iter().enumerate() {
                for (event, t) in &terms[i + 1..] {
                    if s == t || rows.len() >= PAIRED {
                        continue;
                    }
                    let args = vec![s.clone(), t.clone()];
                    rows.extend(self.filled(offer, args, *event, fuel).map(Rc::new));
                }
            }
        }
        !rules.is_empty()
    }

    fn one_to_one(&self, rule: &Spec<'a>) -> bool {
        let forms = self.forms;
        let [x, y] = &rule.params[..] else {
            return false;
        };
        let (x, y) = (forms.make(x.name, None), forms.make(y.name, None));
        let form = forms.read(&rule.statement);
        forms.atoms(form).iter().any(|&atom| {
            let Some((s, t)) = forms.sides(atom) else {
                return false;
            };
            let plain = |s| forms.args(s).len() == 1;
            let own = [forms.args(s), forms.args(t)].concat();
            let both = own == [x, y] || own == [y, x];
            let says = forms.implies(atom, forms.equal(x, y));
            plain(s)
                && plain(t)
                && both
                && forms.call(s).0 == forms.call(t).0
                && forms.same(form, says)
        })
    }

    fn instance(&self, event: &str, index: usize, fuel: &mut usize) -> Option<Instance> {
        let (offer, args) = self.names.request(self.scope, event)?;
        self.filled(offer, args, index, fuel)
    }

    fn filled(
        &self,
        offer: usize,
        args: Vec<Term<'a, Word<'a>>>,
        index: usize,
        fuel: &mut usize,
    ) -> Option<Instance> {
        let rule = &self.scope.rules[offer];
        let args = self.arguments(rule, args)?;
        let shown: Vec<_> = args.iter().map(ToString::to_string).collect();
        let observed = json!({"event":index,"rule":rule.name,"arguments":shown});
        self.written(offer, args, observed, fuel)
    }

    fn written(
        &self,
        offer: usize,
        args: Vec<Term<'a, Word<'a>>>,
        observed: Value,
        fuel: &mut usize,
    ) -> Option<Instance> {
        let rule = &self.scope.rules[offer];
        let forms = self.forms;
        let terms = args.iter().map(|t| forms.reduced(forms.term(t)));
        let terms: Vec<_> = terms.map(|t| forms.gathered(t)).collect();
        let args: Vec<_> = terms.iter().map(|&t| forms.written(t)).collect();
        let form = self.scope.instance(rule, &args, fuel)?;
        Some(Instance {
            form: forms.reduce(forms.read(&form)),
            rule: rule.name.into(),
            args: terms,
            reason: Term::call(rule.name.into(), args).to_string(),
            observed,
            offer,
        })
    }

    /// Z3 may use `code(o)` where any number would do. Then one that is
    /// always there does.
    fn anywhere(&self, row: &Instance, fuel: &mut usize) -> Option<Instance> {
        if row.args.iter().all(|&t| self.forms.sure(t)) {
            return None;
        }
        let params = &self.scope.rules[row.offer].params;
        let args = row
            .args
            .iter()
            .zip(params)
            .map(|(&t, param)| match self.forms.sure(t) {
                true => Some(self.forms.written(t)),
                false => self.ground(param.sort.name, 0),
            });
        let args = args.collect::<Option<_>>()?;
        self.written(row.offer, args, row.observed.clone(), fuel)
    }

    /// Z3 asks for a rule at `Empty` where it takes t, or a part of t, to be
    /// that. What the rule says of t itself may do without a case.
    fn of_values(
        &self,
        fuel: &mut usize,
        seen: &mut BTreeSet<String>,
        rows: &mut Vec<Rc<Instance>>,
    ) {
        let forms = self.forms;
        let goal = forms.read(&self.scope.target.statement);
        let formed = |row: &&Rc<Instance>| row.args.iter().any(|&t| forms.is_form(t));
        let asked = forms.near(rows, Some(goal));
        let asked: Vec<_> = asked.iter().filter(formed).cloned().collect();
        let mut added = 0;
        for of_goal in [true, false] {
            // The second time also the parts that the first rows speak of.
            let values = match of_goal {
                true => forms.values_in(goal),
                false => forms.parts_in(rows, goal),
            };
            for row in &asked {
                for args in self.at_values(row, &values, of_goal) {
                    if added >= PAIRED {
                        return;
                    }
                    let row = self.written(row.offer, args, row.observed.clone(), fuel);
                    if let Some(row) = row.filter(|row| seen.insert(row.reason.clone())) {
                        added += 1;
                        rows.push(Rc::new(row));
                    }
                }
            }
        }
    }

    /// The arguments of a row with these values, or parts of them, in place
    /// of forms.
    fn at_values(
        &self,
        row: &Instance,
        values: &[T],
        inside: bool,
    ) -> Vec<Vec<Term<'a, Word<'a>>>> {
        let forms = self.forms;
        let rule = &self.scope.rules[row.offer];
        let params = rule.params.iter().map(|p| forms.make(p.name, None));
        let params: Vec<_> = params.collect();
        let mut all = vec![];
        for &v in values {
            let same = rule.params.iter().zip(&params);
            let same = same.filter(|(param, _)| forms.is_kind(v, param.sort.name));
            all.extend(same.map(|(_, &x)| vec![(x, v)]));
            if inside {
                all.extend(forms.parts_for(forms.read(&rule.statement), v));
            }
        }
        let mut found = vec![];
        for new in all {
            let args = params.iter().zip(&row.args).map(|(x, &old)| {
                let new = new.iter().find(|(name, _)| name == x);
                match new.filter(|_| forms.is_form(old)) {
                    Some(&(_, new)) => new,
                    None => old,
                }
            });
            let args: Vec<_> = args.collect();
            if args != row.args {
                found.push(args.iter().map(|&t| forms.written(t)).collect());
            }
        }
        found
    }

    fn arguments(
        &self,
        rule: &Spec<'a>,
        args: Vec<Term<'a, Word<'a>>>,
    ) -> Option<Vec<Term<'a, Word<'a>>>> {
        if args.len() == rule.params.len() {
            let sorts = rule.params.iter().map(|p| p.sort.name);
            let fixed = args
                .iter()
                .zip(sorts)
                .map(|(t, sort)| self.writable(t, sort));
            return fixed.collect();
        }
        for (left, gone) in self.simplified(rule) {
            if left.len() == args.len()
                && let Some(args) = self.restored(rule, &left, &gone, &args)
            {
                return Some(args);
            }
        }
        None
    }

    fn restored(
        &self,
        rule: &Spec<'a>,
        left: &[&'a str],
        gone: &Map<'a>,
        args: &[Term<'a, Word<'a>>],
    ) -> Option<Vec<Term<'a, Word<'a>>>> {
        let mut map = Map::new();
        for param in &rule.params {
            let term = match left.iter().position(|&name| name == param.name) {
                Some(i) => self.writable(&args[i], param.sort.name)?,
                None if gone.contains_key(param.name) => continue,
                None => self.ground(param.sort.name, 0)?,
            };
            map.insert(param.name, self.forms.term(&term));
        }
        let fixed = |name| match gone.get(name) {
            Some(&term) => self.forms.substitute(term, &map),
            None => map[name],
        };
        let terms = rule
            .params
            .iter()
            .map(|p| self.forms.written(fixed(p.name)));
        Some(terms.collect())
    }

    /// Replace each made-up constant by some term of its sort.
    fn writable(&self, t: &Term<'a, Word<'a>>, sort: &str) -> Option<Term<'a, Word<'a>>> {
        if t.name.text() == INVENTED {
            return self.ground(sort, 0);
        }
        let args = match &t.args {
            Some(args) if !args.is_empty() => {
                let rank = self
                    .scope
                    .symbols()
                    .find(|(name, ..)| *name == t.name.text());
                let Some(rank) = rank else {
                    // A part of a value.
                    return (!invented(t)).then(|| t.clone());
                };
                let args = args.iter().zip(rank.1);
                Some(
                    args.map(|(t, sort)| self.writable(t, sort))
                        .collect::<Option<_>>()?,
                )
            }
            args => args.clone(),
        };
        Some(Term {
            name: t.name,
            args,
            short: None,
        })
    }

    fn ground(&self, sort: &str, depth: usize) -> Option<Term<'a, Word<'a>>> {
        let params = &self.scope.target.params;
        if let Some(param) = params.iter().find(|p| p.sort.name == sort) {
            return Some(Term {
                name: param.name.into(),
                args: None,
                short: None,
            });
        }
        let makers = || {
            self.scope
                .symbols()
                .filter(|(_, _, out)| *out == Some(sort))
        };
        if let Some((name, ..)) = makers().find(|(_, inputs, _)| inputs.is_empty()) {
            return Some(Term::call(name.into(), vec![]));
        }
        if depth > 4 {
            return None;
        }
        makers().find_map(|(name, inputs, _)| {
            let args = inputs.iter().map(|input| {
                let other = *input != sort;
                other.then(|| self.ground(input, depth + 1)).flatten()
            });
            Some(Term::call(name.into(), args.collect::<Option<_>>()?))
        })
    }

    /// The forms of the rule that Z3 may have seen: which parameters are
    /// left, and the terms that stand for the others.
    fn simplified(&self, rule: &Spec<'a>) -> Vec<(Vec<&'a str>, Map<'a>)> {
        let mut found = vec![];
        let form = self.forms.read(&rule.statement);
        self.simplify(rule, Map::new(), self.forms.tidy(form), &mut found);
        found
    }

    fn simplify(
        &self,
        rule: &Spec<'a>,
        gone: Map<'a>,
        form: F,
        found: &mut Vec<(Vec<&'a str>, Map<'a>)>,
    ) {
        let forms = self.forms;
        let mut used = BTreeSet::new();
        for atom in forms.atoms(form) {
            if forms.fixed(atom).is_none() {
                for t in forms.operands(atom) {
                    self.parameters(t, &mut used);
                }
            }
        }
        let names = rule.params.iter().map(|p| p.name);
        let left: Vec<_> = names.filter(|name| !gone.contains_key(name)).collect();
        let kept = left.iter().copied().filter(|name| used.contains(name));
        let next = (kept.collect(), gone.clone());
        if found.contains(&next) || found.len() > 64 {
            return;
        }
        found.push(next);
        let mut equations = vec![];
        self.conditions(form, true, &mut equations);
        for (s, t) in equations {
            for (name, term) in [(s, t), (t, s)] {
                let (name, None) = forms.call(name) else {
                    continue;
                };
                let mut inside = BTreeSet::new();
                self.parameters(term, &mut inside);
                if !left.contains(&name) || inside.contains(name) {
                    continue;
                }
                let map = Map::from([(name, term)]);
                let replaced = |(&k, &t)| (k, forms.substitute(t, &map));
                let mut gone: Map = gone.iter().map(replaced).collect();
                gone.insert(name, term);
                let form = forms.tidy(forms.instance(form, &map));
                self.simplify(rule, gone, form, found);
            }
        }
    }

    fn parameters(&self, t: T, names: &mut BTreeSet<&'a str>) {
        match self.forms.call(t) {
            (name, None) => {
                names.insert(name);
            }
            (_, Some(args)) => {
                for &arg in args.iter() {
                    self.parameters(arg, names);
                }
            }
        }
    }

    /// The equations that stand as conditions of the rule.
    fn conditions(&self, f: F, positive: bool, found: &mut Vec<(T, T)>) {
        match self.forms.node(f) {
            Node::Implies(a, b) if positive => {
                self.conditions(a, false, found);
                self.conditions(b, true, found);
            }
            Node::And(fs) if !positive => {
                fs.iter().for_each(|&f| self.conditions(f, false, found));
            }
            Node::Or(fs) if positive => {
                fs.iter().for_each(|&f| self.conditions(f, true, found));
            }
            Node::Not(f) => self.conditions(f, !positive, found),
            Node::Equal(s, t) if !positive => found.push((s, t)),
            _ => {}
        }
    }
}
