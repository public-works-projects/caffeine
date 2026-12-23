use super::{Evaluator, Gate, Key, MAX_ORIGINS, Scope, Value, needs};
use crate::service::definedness::analysis::definitions::{spend, variable};
use caffeine_kernel::syntax::{Equation, Expr};

impl<'a> Evaluator<'a> {
    pub(super) fn definition(
        &mut self,
        head: &'a str,
        equations: &'a [Equation],
        args: &[Value],
        depth: usize,
    ) -> Result<Value, ()> {
        let mut call = self.opaque(head, args)?;
        if self.active.contains(head) {
            self.unresolved = true;
            call.domain = Gate::FALSE;
            return Ok(call);
        }
        for equation in equations {
            spend(&mut self.visits, 1)?;
            if let Some(scope) = self.match_clause(&equation.lhs, args)? {
                self.origin(equation)?;
                self.active.insert(head);
                let value = self.eval(&equation.rhs, &scope, depth);
                self.active.remove(head);
                return self.with_arguments(value?, call, args);
            }
        }
        for equation in equations {
            self.origin(equation)?;
        }
        self.unresolved = true;
        call.domain = Gate::FALSE;
        Ok(call)
    }

    fn origin(&mut self, equation: &Equation) -> Result<(), ()> {
        let key = (equation.pos.line, equation.pos.column);
        if self.origins.len() == MAX_ORIGINS && !self.origins.contains(&key) {
            return Err(());
        }
        self.origins.insert(key);
        Ok(())
    }

    fn with_arguments(
        &mut self,
        mut result: Value,
        call: Value,
        args: &[Value],
    ) -> Result<Value, ()> {
        result.needs = needs(args.iter().chain([&result]))?;
        result.domain = self.logic.and(call.domain, result.domain);
        result.guard_note = result.guard_note.or(call.guard_note);
        result.decisive_note = result.decisive_note.or(call.decisive_note);
        if let Some(truth) = &mut result.truth {
            truth.yes = self.logic.and(call.domain, truth.yes);
            truth.no = self.logic.and(call.domain, truth.no);
        }
        Ok(result)
    }

    fn match_clause(&mut self, lhs: &'a Expr, args: &[Value]) -> Result<Option<Scope<'a>>, ()> {
        let patterns = match lhs {
            Expr::App(_, patterns) => patterns.as_slice(),
            Expr::Name(_) => &[],
            _ => return Err(()),
        };
        if patterns.len() != args.len() {
            return Err(());
        }
        let mut scope = Scope::new();
        for (pattern, arg) in patterns.iter().zip(args) {
            spend(&mut self.visits, 1)?;
            if let Some(var) = variable(pattern)
                && !self.catalog.constructor(var)
            {
                scope.insert(var, arg.clone());
            } else if !self.match_constructor(pattern, arg, &mut scope)? {
                return Ok(None);
            }
        }
        Ok(Some(scope))
    }

    fn match_constructor(
        &mut self,
        pattern: &'a Expr,
        arg: &Value,
        scope: &mut Scope<'a>,
    ) -> Result<bool, ()> {
        let (head, fields) = match pattern {
            Expr::App(head, fields) => (head, fields.as_slice()),
            Expr::Name(head) => (head, &[][..]),
            _ => return Err(()),
        };
        let Key::App(actual, values) = &self.keys[arg.key] else {
            return Ok(false);
        };
        if head != actual || fields.len() != values.len() {
            return Ok(false);
        }
        for (field, key) in fields.iter().zip(values) {
            spend(&mut self.visits, 1)?;
            let var = variable(field).ok_or(())?;
            let mut value = Value::plain(*key);
            if let Key::Number(number) = self.keys[*key] {
                value.number = Some(number);
            }
            // The whole constructor domain is enforced by with_arguments.
            scope.insert(var, value);
        }
        Ok(true)
    }
}
