//! Partial interpretation of already type-validated, unnormalized source.
mod applications;
mod calls;
mod quantifiers;

use super::{
    definitions::{Catalog, spend},
    logic::{Atom, Gate, Logic, Truth},
    numbers::Number,
};
use caffeine_kernel::syntax::{Expr, Pos};
use std::collections::{BTreeMap, BTreeSet, HashMap};

const MAX_VISITS: usize = 2_048;
const MAX_DEPTH: usize = 64;
const MAX_NEEDS: usize = 32;
const MAX_ORIGINS: usize = 32;

#[derive(Clone)]
pub(super) struct Value {
    key: usize,
    domain: Gate,
    truth: Option<Truth>,
    number: Option<Number>,
    needs: BTreeSet<Gate>,
    pub(super) guard_note: Option<String>,
    pub(super) decisive_note: Option<String>,
}

#[derive(Clone, Eq, Hash, PartialEq)]
enum Key<'a> {
    Number(Number),
    App(&'a str, Vec<usize>),
    Logic(&'static str, Vec<usize>),
    Local(usize, &'a str),
}

type Scope<'a> = BTreeMap<&'a str, Value>;

pub(super) struct Evaluator<'a> {
    catalog: &'a Catalog<'a>,
    logic: Logic,
    keys: Vec<Key<'a>>,
    indices: HashMap<Key<'a>, usize>,
    next_local: usize,
    visits: usize,
    active: BTreeSet<&'a str>,
    origins: BTreeSet<(usize, usize)>,
    divisors: HashMap<Gate, String>,
    pub(super) unresolved: bool,
}

impl<'a> Evaluator<'a> {
    pub(super) fn new(catalog: &'a Catalog<'a>) -> Self {
        Self {
            catalog,
            logic: Logic::default(),
            keys: Vec::new(),
            indices: HashMap::new(),
            next_local: 0,
            visits: MAX_VISITS,
            active: BTreeSet::new(),
            origins: BTreeSet::new(),
            divisors: HashMap::new(),
            unresolved: false,
        }
    }

    pub(super) fn scope(
        &mut self,
        names: impl IntoIterator<Item = &'a str>,
    ) -> Result<Scope<'a>, ()> {
        let mut scope = Scope::new();
        for name in names {
            spend(&mut self.visits, 1)?;
            scope.insert(name, self.local(name));
        }
        Ok(scope)
    }

    pub(super) fn statement(
        &mut self,
        premises: &'a [(String, Expr)],
        goal: &'a Expr,
        scope: &Scope<'a>,
    ) -> Result<Value, ()> {
        let mut value = self.eval(goal, scope, 0)?;
        for (_, premise) in premises.iter().rev() {
            let premise = self.eval(premise, scope, 0)?;
            let premise = self.negated(premise)?;
            value = self.disjoin(premise, value, true)?;
        }
        Ok(value)
    }

    pub(super) fn checked(&mut self, value: &Value) -> Result<bool, ()> {
        self.logic.tautology(value.domain)
    }

    pub(super) fn guarded(&self, value: &Value) -> bool {
        value.needs.is_empty() && !self.unresolved
    }

    pub(super) fn origins(&self) -> Vec<Pos> {
        self.origins
            .iter()
            .map(|&(line, column)| Pos { line, column })
            .collect()
    }

    pub(super) fn eval(
        &mut self,
        expr: &'a Expr,
        scope: &Scope<'a>,
        depth: usize,
    ) -> Result<Value, ()> {
        spend(&mut self.visits, 1)?;
        if depth >= MAX_DEPTH {
            return Err(());
        }
        match expr {
            Expr::Name(name) => {
                if let Some(local) = scope.get(name.as_str()) {
                    return Ok(local.clone());
                }
                if let Some(n) = Number::read(name) {
                    return Ok(self.number(n));
                }
                self.application(name, &[], depth + 1)
            }
            Expr::App(head, args) => {
                let mut values = Vec::new();
                for arg in args {
                    values.push(self.eval(arg, scope, depth + 1)?);
                }
                self.application(head, &values, depth + 1)
            }
            Expr::False => self.constant(false),
            Expr::Eq(a, b) => {
                let a = self.eval(a, scope, depth + 1)?;
                let b = self.eval(b, scope, depth + 1)?;
                self.equality(a, b)
            }
            Expr::Or(a, b) | Expr::Imp(a, b) => {
                let mut a = self.eval(a, scope, depth + 1)?;
                let b = self.eval(b, scope, depth + 1)?;
                if matches!(expr, Expr::Imp(_, _)) {
                    a = self.negated(a)?;
                }
                self.disjoin(a, b, matches!(expr, Expr::Imp(_, _)))
            }
            Expr::Forall(param, body) => self.quantifier(param, body, scope, depth + 1),
        }
    }

    fn intern(&mut self, key: Key<'a>) -> usize {
        use std::collections::hash_map::Entry;
        match self.indices.entry(key) {
            Entry::Occupied(slot) => *slot.get(),
            Entry::Vacant(slot) => {
                let id = self.keys.len();
                self.keys.push(slot.key().clone());
                slot.insert(id);
                id
            }
        }
    }

    fn local(&mut self, name: &'a str) -> Value {
        let key = self.intern(Key::Local(self.next_local, name));
        self.next_local += 1;
        Value::plain(key)
    }

    fn number(&mut self, number: Number) -> Value {
        let key = self.intern(Key::Number(number));
        Value {
            number: Some(number),
            ..Value::plain(key)
        }
    }

    fn truth(&mut self, value: &Value) -> Truth {
        value.truth.unwrap_or_else(|| {
            let atom = self.logic.atom(Atom::Value(value.key));
            self.logic.restrict(value.domain, atom)
        })
    }

    fn boolean(
        &mut self,
        head: &'static str,
        keys: Vec<usize>,
        truth: Truth,
        needs: BTreeSet<Gate>,
    ) -> Result<Value, ()> {
        let key = self.intern(Key::Logic(head, keys));
        Ok(Value {
            key,
            domain: self.logic.defined(truth),
            truth: Some(truth),
            needs,
            ..Value::plain(key)
        })
    }

    fn constant(&mut self, bit: bool) -> Result<Value, ()> {
        let yes = if bit { Gate::TRUE } else { Gate::FALSE };
        self.boolean(
            if bit { "true" } else { "false" },
            vec![],
            Truth { yes, no: yes.not() },
            BTreeSet::new(),
        )
    }

    fn negated(&mut self, value: Value) -> Result<Value, ()> {
        let truth = self.truth(&value).not();
        let mut negated = self.boolean("not", vec![value.key], truth, value.needs)?;
        negated.guard_note = value.guard_note;
        negated.decisive_note = value.decisive_note;
        Ok(negated)
    }

    fn disjoin(
        &mut self,
        mut left: Value,
        mut right: Value,
        implication: bool,
    ) -> Result<Value, ()> {
        let (a, b) = (self.truth(&left), self.truth(&right));
        let truth = Truth {
            yes: self.logic.or(a.yes, b.yes),
            no: self.logic.and(a.no, b.no),
        };
        self.mask(&mut left, b.yes);
        self.mask(&mut right, a.yes);
        let keys = vec![left.key, right.key];
        let mut result = self.boolean("or", keys, truth, needs([&left, &right])?)?;
        result.guard_note = left.guard_note.or(right.guard_note);
        result.decisive_note = if a.yes == Gate::TRUE && right.domain != Gate::TRUE {
            left.decisive_note.or_else(|| {
                Some(
                    if implication {
                        "The antecedent is false."
                    } else {
                        "A Boolean branch determines the value of the formula."
                    }
                    .into(),
                )
            })
        } else if b.yes == Gate::TRUE && left.domain != Gate::TRUE {
            right.decisive_note.or_else(|| {
                Some(
                    if implication {
                        "The consequent is true."
                    } else {
                        "A Boolean branch determines the value of the formula."
                    }
                    .into(),
                )
            })
        } else {
            left.decisive_note.or(right.decisive_note)
        };
        Ok(result)
    }

    fn mask(&self, value: &mut Value, deciding: Gate) {
        let need = deciding.not();
        if !deciding.fixed() && value.needs.remove(&need) {
            let name = self.divisors.get(&need);
            value.guard_note = Some(match name {
                Some(name) => format!("A local guard excludes zero for divisor `{name}`."),
                None => "A local guard excludes zero for the same divisor term.".into(),
            });
        }
    }
}

impl Value {
    fn plain(key: usize) -> Self {
        Self {
            key,
            domain: Gate::TRUE,
            truth: None,
            number: None,
            needs: BTreeSet::new(),
            guard_note: None,
            decisive_note: None,
        }
    }
}

fn abbreviated(name: &str) -> String {
    let prefix = name.chars().take(64).collect::<String>();
    if prefix.len() == name.len() {
        prefix
    } else {
        format!("{prefix}…")
    }
}

fn needs<'a>(values: impl IntoIterator<Item = &'a Value>) -> Result<BTreeSet<Gate>, ()> {
    let mut result = BTreeSet::new();
    for value in values {
        result.extend(&value.needs);
        if result.len() > MAX_NEEDS {
            return Err(());
        }
    }
    Ok(result)
}
