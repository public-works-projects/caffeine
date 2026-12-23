use super::Env;
use crate::core::{BOOL, EXPRESSION_DEPTH, Kind, Locals, Term, expect_sort};
use crate::syntax::{Error, Expr, Param, Pos, word};

impl Env {
    pub fn lower(&self, e: &Expr, locals: &Locals, pos: Pos) -> Result<Term, Error> {
        let term = self.lower_at(e, locals, &mut Vec::new(), pos, 0)?;
        term.require_size(0, pos)?;
        Ok(term)
    }

    fn lower_at(
        &self,
        expr: &Expr,
        locals: &Locals,
        bound: &mut Vec<Param>,
        pos: Pos,
        depth: usize,
    ) -> Result<Term, Error> {
        if depth >= EXPRESSION_DEPTH {
            return Err(pos.error("expression nesting limit exceeded"));
        }
        let child_depth = depth + 1;
        match expr {
            Expr::Name(name) => self.lower_name(name, locals, bound, pos),
            Expr::App(name, args) => {
                if locals.contains_key(name) || bound.iter().any(|p| p.name == *name) {
                    return Err(
                        pos.error(format!("local `{name}` cannot be applied as a function"))
                    );
                }
                let args = args
                    .iter()
                    .map(|arg| self.lower_at(arg, locals, bound, pos, child_depth))
                    .collect::<Result<Vec<_>, _>>()?;
                self.lower_app(name, args, pos)
            }
            Expr::Eq(left, right) | Expr::Or(left, right) | Expr::Imp(left, right) => {
                let left = self.lower_at(left, locals, bound, pos, child_depth)?;
                let right = self.lower_at(right, locals, bound, pos, child_depth)?;
                lower_connective(expr, left, right, pos)
            }
            Expr::Forall(param, body) => {
                self.lower_forall(param, body, locals, bound, pos, child_depth)
            }
            Expr::False => Ok(Term::new(BOOL, Kind::False)),
        }
    }

    fn lower_name(
        &self,
        name: &str,
        locals: &Locals,
        bound: &[Param],
        pos: Pos,
    ) -> Result<Term, Error> {
        if let Some((index, param)) = bound.iter().rev().enumerate().find(|(_, p)| p.name == name) {
            return Ok(Term::new(param.sort.as_str(), Kind::Bound(index)));
        }
        if let Some(sort) = locals.get(name) {
            if name.contains(['[', ']', ',']) || Self::reserved_numeric_name(name) {
                return Err(pos.error(format!("invalid local name `{name}`")));
            }
            self.require_sort(sort, pos)?;
            return Ok(Term::new(sort.as_str(), Kind::Local(name.into())));
        }
        self.lower_app(name, Vec::new(), pos)
    }

    fn lower_forall(
        &self,
        param: &Param,
        body: &Expr,
        locals: &Locals,
        bound: &mut Vec<Param>,
        pos: Pos,
        child_depth: usize,
    ) -> Result<Term, Error> {
        // A reopened snapshot may have a synthetic $snapshot.N binder.
        if param.name.contains(['[', ']', ',']) || Self::reserved_numeric_name(&param.name) {
            return Err(pos.error(format!("invalid binder name `{}`", param.name)));
        }
        self.require_fresh(&param.name, pos)?;
        self.require_sort(&param.sort, pos)?;
        if locals.contains_key(&param.name) || bound.iter().any(|p| p.name == param.name) {
            return Err(pos.error(format!("binder `{}` shadows a local", param.name)));
        }
        bound.push(param.clone());
        let body = self.lower_at(body, locals, bound, pos, child_depth);
        bound.pop();
        let body = body?;
        expect_sort(&body, BOOL, pos)?;
        Ok(Term::new(
            BOOL,
            Kind::Forall(param.sort.as_str().into(), body),
        ))
    }

    /// Use the same checked builtin rank as source inequalities.
    pub(crate) fn int_less(&self, left: Term, right: Term, pos: Pos) -> Result<Term, Error> {
        let result = self.lower_app("$int.lt", vec![left, right], pos)?;
        result.require_size(0, pos)?;
        Ok(result)
    }

    pub(crate) fn int_le(&self, left: Term, right: Term, pos: Pos) -> Result<Term, Error> {
        let result = self.lower_app("$int.le", vec![left, right], pos)?;
        result.require_size(0, pos)?;
        Ok(result)
    }

    pub(crate) fn int_zero(&self, pos: Pos) -> Result<Term, Error> {
        self.lower_app("$int.0", vec![], pos)
    }

    fn lower_app(&self, name: &str, args: Vec<Term>, pos: Pos) -> Result<Term, Error> {
        if name == "$ite" {
            return self.lower_conditional(args, pos);
        }
        if let Some(operator) = name.strip_prefix("$scalar.") {
            return self.lower_scalar(operator, args, pos);
        }
        if name == "$word" || name.starts_with("$word.") {
            return lower_word(name, args, pos);
        }
        self.lower_ranked_app(name, args, pos)
    }

    fn lower_ranked_app(&self, name: &str, args: Vec<Term>, pos: Pos) -> Result<Term, Error> {
        let signature = self.rank(name, pos)?;
        if args.len() != signature.inputs.len() {
            return Err(pos.error(format!(
                "`{name}` expects {} arguments, got {}",
                signature.inputs.len(),
                args.len()
            )));
        }
        for (arg, input) in args.iter().zip(&signature.inputs) {
            expect_sort(arg, input, pos)?;
        }
        Ok(Term::new(
            signature.output.as_str(),
            Kind::App(name.into(), args),
        ))
    }

    fn lower_scalar(&self, operator: &str, mut args: Vec<Term>, pos: Pos) -> Result<Term, Error> {
        let (operand, fixed) = match (operator, args.as_slice()) {
            ("neg", [operand]) => (operand, "mul"),
            ("add" | "mul" | "lt" | "le" | "gt" | "ge", [operand, _]) => (operand, operator),
            _ => return Err(pos.error("invalid scalar operator or arity")),
        };
        let (prefix, negative_unit) = match operand.sort() {
            "Int" => ("$int", "$int.-1"),
            "Real" => ("$real", "$real.-1/1"),
            _ => return Err(pos.error("scalar arithmetic requires Int or Real operands")),
        };
        if operator == "neg" {
            let unit = self.lower_ranked_app(negative_unit, Vec::new(), pos)?;
            args.insert(0, unit);
        }
        self.lower_ranked_app(&format!("{prefix}.{fixed}"), args, pos)
    }

    pub(crate) fn lower_conditional(&self, args: Vec<Term>, pos: Pos) -> Result<Term, Error> {
        let [guard, yes, no] = args.as_slice() else {
            return Err(pos.error("a conditional needs a guard and two branches"));
        };
        expect_sort(guard, BOOL, pos)?;
        expect_sort(no, yes.sort(), pos)?;
        if yes.sort() == BOOL {
            // (guard ∧ yes) ∨ (¬guard ∧ no), expressed with existing connectives.
            let and = |a, b| Term::negate(Term::imp(a, Term::negate(b)));
            return Ok(Term::disj(
                and(guard.clone(), yes.clone()),
                and(Term::negate(guard.clone()), no.clone()),
            ));
        }
        self.lower_app(&format!("$ite.{}", yes.sort()), args, pos)
    }
}

fn lower_word(name: &str, args: Vec<Term>, pos: Pos) -> Result<Term, Error> {
    if let Some((width, _)) = word::literal(name) {
        if !args.is_empty() {
            return Err(pos.error("a word literal takes no arguments"));
        }
        return Ok(Term::new(
            format!("Word[{width}]"),
            Kind::App(name.into(), args),
        ));
    }
    let Some(operation) = word::operator(name) else {
        return Err(pos.error("invalid fixed-width word literal or operator"));
    };
    let [left, right] = args.as_slice() else {
        return Err(pos.error(format!("`{operation}` expects two word operands")));
    };
    if word::width(left.sort()).is_none() {
        return Err(pos.error(format!("`{operation}` requires word operands")));
    }
    expect_sort(right, left.sort(), pos)?;
    let sort = if matches!(name, "$word.add" | "$word.sub") {
        left.sort()
    } else {
        BOOL
    };
    Ok(Term::new(sort.to_owned(), Kind::App(name.into(), args)))
}

fn lower_connective(expr: &Expr, left: Term, right: Term, pos: Pos) -> Result<Term, Error> {
    let kind = match expr {
        Expr::Eq(_, _) => {
            expect_sort(&right, left.sort(), pos)?;
            Kind::Eq(left, right)
        }
        _ => {
            expect_sort(&left, BOOL, pos)?;
            expect_sort(&right, BOOL, pos)?;
            if matches!(expr, Expr::Or(..)) {
                Kind::Or(left, right)
            } else {
                Kind::Imp(left, right)
            }
        }
    };
    Ok(Term::new(BOOL, kind))
}
