//! Universals use a sufficient pointwise test and sampled counterexamples.
//! Existentials use the dual via the source parser's negations.
use super::{Atom, Evaluator, Expr, Gate, Key, Number, Scope, Truth, Value, abbreviated};
use caffeine_kernel::syntax::Param;

impl<'a> Evaluator<'a> {
    pub(super) fn quantifier(
        &mut self,
        param: &'a Param,
        body: &'a Expr,
        scope: &Scope<'a>,
        depth: usize,
    ) -> Result<Value, ()> {
        let mut scope = scope.clone();
        let local = self.local(&param.name);
        scope.insert(&param.name, local);
        let generic = self.eval(body, &scope, depth)?;
        let generic_truth = self.truth(&generic);
        let mut truth = Truth {
            yes: if self.logic.tautology(generic_truth.yes)? {
                Gate::TRUE
            } else {
                Gate::FALSE
            },
            no: Gate::FALSE,
        };
        let key = self.intern(Key::Logic("forall", vec![generic.key]));
        if self.logic.tautology(generic.domain)? {
            let atom = self.logic.atom(Atom::Value(key));
            truth.yes = self.logic.or(truth.yes, atom);
            truth.no = atom.not();
        }
        let mut decisive = generic.decisive_note;
        for (sample, displayed) in self.samples(&param.sort)? {
            scope.insert(&param.name, sample);
            let value = self.eval(body, &scope, depth)?;
            let witness = self.truth(&value).no;
            if witness == Gate::TRUE && truth.no != Gate::TRUE {
                decisive = Some(format!(
                    "The quantified subformula is decided at `{} = {displayed}`.",
                    abbreviated(&param.name),
                ));
            }
            truth.no = self.logic.or(truth.no, witness);
        }
        let mut result = self.boolean("forall", vec![generic.key], truth, generic.needs)?;
        result.guard_note = generic.guard_note;
        result.decisive_note = decisive;
        Ok(result)
    }

    fn samples(&mut self, sort: &str) -> Result<Vec<(Value, &'static str)>, ()> {
        Ok(match sort {
            "Int" => [0, 1, -1]
                .into_iter()
                .zip(["0", "1", "-1"])
                .map(|(n, text)| (self.number(Number::Int(n)), text))
                .collect(),
            "Real" => [0, 1, -1]
                .into_iter()
                .zip(["0.0", "1.0", "-1.0"])
                .map(|(n, text)| (self.number(Number::Real(n, 1)), text))
                .collect(),
            "Bool" => vec![
                (self.constant(false)?, "false"),
                (self.constant(true)?, "true"),
            ],
            _ => vec![],
        })
    }
}
