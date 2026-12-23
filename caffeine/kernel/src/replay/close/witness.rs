use super::Context;
use crate::Result;
use crate::core::{Env, Term};
use crate::syntax::{Expr, Pos, Use};

// [Skolem1920] T. Skolem, Logisch-kombinatorische Untersuchungen (1920),
// pp. 5–6. CLOSE-WITNESS chooses fresh constants only at existential
// positions with no surrounding retained universal.
pub(super) fn introduce(cx: &mut Context<'_>, item: &Use, formula: Term) -> Result<Vec<Term>> {
    let guard = formula
        .as_imp()
        .is_some_and(|(left, _)| left.as_forall().is_some());
    let mut names = item.witnesses.iter();
    let mut scope = Witnesses {
        cx,
        names: &mut names,
        pos: item.pos,
    };
    let instantiated = scope.replace(&formula, true)?;
    if let Some(extra) = names.next() {
        return Err(item.pos.error(format!("unexpected witness '{extra}'")));
    }
    // For (∀x. F(x) → R(x)) → E the single replacement is equivalent
    // to the two guarded clauses. Neither member is asserted unconditionally.
    if guard
        && let Some((body, consequence)) = instantiated.as_imp()
        && let Some((source, target)) = body.as_imp()
    {
        return Ok(vec![
            Term::disj(consequence.clone(), source.clone()),
            Term::disj(consequence.clone(), Term::negate(target.clone())),
        ]);
    }
    Ok(vec![instantiated])
}

struct Witnesses<'a, 'b, 'c> {
    cx: &'a mut Context<'b>,
    names: &'a mut std::slice::Iter<'c, String>,
    pos: Pos,
}

impl Witnesses<'_, '_, '_> {
    fn replace(&mut self, term: &Term, positive: bool) -> Result<Term> {
        if !term.has_quantifier() {
            return Ok(term.clone());
        }
        if let Some((a, b)) = term.as_imp() {
            return Ok(Term::imp(
                self.replace(a, !positive)?,
                self.replace(b, positive)?,
            ));
        }
        if let Some((a, b)) = term.as_or() {
            return Ok(Term::disj(
                self.replace(a, positive)?,
                self.replace(b, positive)?,
            ));
        }
        if let Some(sort) = term.as_forall() {
            if positive {
                return Err(self
                    .pos
                    .error("cannot introduce a witness under a retained universal"));
            }
            let name = self
                .names
                .next()
                .ok_or_else(|| self.pos.error("missing fresh witness name after 'with'"))?;
            if Env::reserved_numeric_name(name) {
                return Err(self.pos.error(format!("reserved witness name `{name}`")));
            }
            self.cx.fresh(name, self.pos)?;
            self.cx.locals.insert(name.clone(), sort.into());
            let local =
                self.cx
                    .theory
                    .env
                    .lower(&Expr::Name(name.clone()), &self.cx.locals, self.pos)?;
            return self.replace(&term.instantiate(&local), positive);
        }
        Err(self
            .pos
            .error("quantifier occurs in a term without a supported witness polarity"))
    }
}
