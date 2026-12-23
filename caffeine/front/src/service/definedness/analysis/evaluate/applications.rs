use super::{Atom, Evaluator, Gate, Key, Number, Truth, Value, abbreviated, needs};
use crate::service::definedness::analysis::numbers::{comparison, division_head, operation};
use std::cmp::Ordering;

impl<'a> Evaluator<'a> {
    pub(super) fn application(
        &mut self,
        head: &'a str,
        args: &[Value],
        depth: usize,
    ) -> Result<Value, ()> {
        if head == "$ite" || head.starts_with("$ite.") {
            let [g, a, b] = args else { return Err(()) };
            return self.conditional(g, a, b);
        }
        if let Some(equations) = self.catalog.definitions.get(head).copied() {
            return self.definition(head, equations, args, depth);
        }
        if let Some(comparison) = comparison(head) {
            let [a, b] = args else { return Err(()) };
            return self.comparison(a, b, comparison);
        }
        let mut value = self.opaque(head, args)?;
        if division_head(head) {
            let [_, divisor] = args else { return Err(()) };
            let zero = if head == "$real.div" {
                Number::Real(0, 1)
            } else {
                Number::Int(0)
            };
            let zero = self.number(zero);
            let nonzero = self.equal_atom(divisor, &zero).not();
            value.domain = self.logic.and(value.domain, nonzero);
            if nonzero != Gate::TRUE {
                if let Key::Local(_, name) = self.keys[divisor.key] {
                    self.divisors
                        .entry(nonzero)
                        .or_insert_with(|| abbreviated(name));
                }
                value.needs.insert(nonzero);
            } else if divisor.number.is_some() {
                value.guard_note =
                    Some("The divisor evaluates to a nonzero exact constant.".into());
            }
        }
        let coefficients = args.iter().map(|arg| arg.number).collect::<Vec<_>>();
        value.number = operation(head, &coefficients);
        Ok(value)
    }

    pub(super) fn opaque(&mut self, head: &'a str, args: &[Value]) -> Result<Value, ()> {
        let key = self.intern(Key::App(head, args.iter().map(|a| a.key).collect()));
        let domain = args
            .iter()
            .fold(Gate::TRUE, |acc, a| self.logic.and(acc, a.domain));
        Ok(Value {
            key,
            domain,
            needs: needs(args)?,
            guard_note: args.iter().find_map(|a| a.guard_note.clone()),
            decisive_note: args.iter().find_map(|a| a.decisive_note.clone()),
            ..Value::plain(key)
        })
    }

    pub(super) fn equality(&mut self, a: Value, b: Value) -> Result<Value, ()> {
        let domain = self.logic.and(a.domain, b.domain);
        let truth = if a.truth.is_some() && b.truth.is_some() {
            let (p, q) = (self.truth(&a), self.truth(&b));
            let tt = self.logic.and(p.yes, q.yes);
            let ff = self.logic.and(p.no, q.no);
            let tf = self.logic.and(p.yes, q.no);
            let ft = self.logic.and(p.no, q.yes);
            Truth {
                yes: self.logic.or(tt, ff),
                no: self.logic.or(tf, ft),
            }
        } else {
            let atom = self.equal_atom(&a, &b);
            self.logic.restrict(domain, atom)
        };
        let mut result = self.boolean("=", vec![a.key, b.key], truth, needs([&a, &b])?)?;
        result.guard_note = a.guard_note.or(b.guard_note);
        result.decisive_note = a.decisive_note.or(b.decisive_note);
        Ok(result)
    }

    fn equal_atom(&mut self, a: &Value, b: &Value) -> Gate {
        if a.key == b.key {
            return Gate::TRUE;
        }
        if let Some(order) = a.number.zip(b.number).and_then(|(x, y)| x.compare(y)) {
            return if order == Ordering::Equal {
                Gate::TRUE
            } else {
                Gate::FALSE
            };
        }
        self.logic
            .atom(Atom::Equal(a.key.min(b.key), a.key.max(b.key)))
    }

    fn comparison(
        &mut self,
        a: &Value,
        b: &Value,
        (reverse, weak): (bool, bool),
    ) -> Result<Value, ()> {
        let (a, b) = if reverse { (b, a) } else { (a, b) };
        let eq = self.equal_atom(a, b);
        let strict = if let Some(order) = a.number.zip(b.number).and_then(|(x, y)| x.compare(y)) {
            if order == Ordering::Less {
                Gate::TRUE
            } else {
                Gate::FALSE
            }
        } else {
            let less = self.logic.atom(Atom::Less(a.key, b.key));
            self.logic.and(eq.not(), less)
        };
        let atom = if weak {
            self.logic.or(strict, eq)
        } else {
            strict
        };
        let domain = self.logic.and(a.domain, b.domain);
        let truth = self.logic.restrict(domain, atom);
        let mut result = self.boolean(
            if weak { "<=" } else { "<" },
            vec![a.key, b.key],
            truth,
            needs([a, b])?,
        )?;
        result.guard_note = a.guard_note.clone().or_else(|| b.guard_note.clone());
        result.decisive_note = a.decisive_note.clone().or_else(|| b.decisive_note.clone());
        Ok(result)
    }

    fn conditional(&mut self, guard: &Value, yes: &Value, no: &Value) -> Result<Value, ()> {
        let (mut yes, mut no) = (yes.clone(), no.clone());
        let condition = self.truth(guard);
        let a = self.logic.and(condition.yes, yes.domain);
        let b = self.logic.and(condition.no, no.domain);
        let domain = self.logic.or(a, b);
        let key = self.intern(Key::Logic("if", vec![guard.key, yes.key, no.key]));
        let truth = if yes.truth.is_some() || no.truth.is_some() {
            let p = self.truth(&yes);
            let q = self.truth(&no);
            let a = self.logic.and(condition.yes, p.yes);
            let b = self.logic.and(condition.no, q.yes);
            let c = self.logic.and(condition.yes, p.no);
            let d = self.logic.and(condition.no, q.no);
            Some(Truth {
                yes: self.logic.or(a, b),
                no: self.logic.or(c, d),
            })
        } else {
            None
        };
        self.mask(&mut yes, condition.no);
        self.mask(&mut no, condition.yes);
        let number = if condition.yes == Gate::TRUE {
            yes.number
        } else if condition.no == Gate::TRUE || yes.number == no.number {
            no.number
        } else {
            None
        };
        let decisive_note = if condition.yes == Gate::TRUE && no.domain != Gate::TRUE {
            Some("The condition is true, so only the then branch is required.".into())
        } else if condition.no == Gate::TRUE && yes.domain != Gate::TRUE {
            Some("The condition is false, so only the else branch is required.".into())
        } else {
            guard
                .decisive_note
                .clone()
                .or_else(|| yes.decisive_note.clone())
                .or_else(|| no.decisive_note.clone())
        };
        let needs = needs([guard, &yes, &no])?;
        let guard_note = yes
            .guard_note
            .or(no.guard_note)
            .or_else(|| guard.guard_note.clone());
        Ok(Value {
            key,
            domain,
            truth,
            number,
            needs,
            guard_note,
            decisive_note,
        })
    }
}
