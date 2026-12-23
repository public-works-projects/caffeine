use super::CheckedEquation;
use crate::close;
use crate::core::{BOOL, Kind, Term};
use crate::syntax::{Applied, Error};

impl CheckedEquation {
    // DEF-SPEC. [BarrettEtAlSMTLIB27] §4.2.3 uses universally closed
    // equations. The local explicit equations record justifies admission.
    pub(super) fn facts(self, name: &str) -> Result<Vec<(String, Term)>, Error> {
        let wrap = |body| close(&self.parameters, body, self.pos);
        let stem = self.constructor.as_ref().map_or_else(
            || name.to_owned(),
            |constructor| format!("{name}_{}", Applied::owner(constructor)),
        );
        if self.rhs.sort() == BOOL && self.rhs.has_quantifier() {
            return Ok(vec![
                (
                    format!("{stem}_forward"),
                    wrap(forward(&self.lhs, &self.rhs))?,
                ),
                (
                    format!("{stem}_backward"),
                    wrap(backward(&self.rhs, &self.lhs))?,
                ),
            ]);
        }
        let label = if self.constructor.is_some() {
            stem
        } else {
            format!("{stem}_eq")
        };
        Ok(vec![(label, wrap(Term::eq(self.lhs, self.rhs))?)])
    }
}

// DEF-DIRECTION. LHS terms contain only pattern locals and applications.
// Inserting one under an RHS binder therefore introduces no bound references.
fn forward(lhs: &Term, rhs: &Term) -> Term {
    if let Kind::Forall(sort, body) = rhs.kind() {
        rhs.with_kind(Kind::Forall(sort.clone(), forward(lhs, body)))
    } else {
        Term::imp(lhs.clone(), rhs.clone())
    }
}

fn backward(rhs: &Term, lhs: &Term) -> Term {
    // A leading existential is encoded as not (forall x. not body).
    if let Some(universal) = rhs.as_negation()
        && let Kind::Forall(sort, negated) = universal.kind()
        && let Some(body) = negated.as_negation()
    {
        rhs.with_kind(Kind::Forall(sort.clone(), backward(body, lhs)))
    } else {
        Term::imp(rhs.clone(), lhs.clone())
    }
}
