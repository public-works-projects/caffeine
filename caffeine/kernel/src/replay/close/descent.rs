//! R-TERM-04 TERM-WHOLE, local rule Scope.lean Available.sound.
//! Only a committed statement occurrence licenses a nonstructural call.
//! Neither the current target nor a proof of just one component counts.
use super::{Open, Pos, Term, Use};
use crate::core::arithmetic::Lookup;
use std::ops::ControlFlow;

#[derive(Clone, Default)]
pub(super) struct Claims {
    earlier: Vec<(Pos, Term)>,
    lookup: Lookup,
}

impl Claims {
    pub(super) fn commit(&mut self, pos: Pos, claim: &Term) {
        self.earlier.push((pos, claim.clone()));
    }

    pub(super) fn license(&mut self, item: &Use, decrease: Term) -> ControlFlow<Open, Pos> {
        let claims = self.earlier.iter().map(|(_, claim)| claim);
        let (reason, exhausted) = match self.lookup.first_match(claims, &decrease) {
            Ok(Some(index)) => return ControlFlow::Continue(self.earlier[index].0),
            Ok(None) => ("needs an earlier proof of its whole decrease", false),
            Err(_) => ("exceeded the decrease comparison budget", true),
        };
        let text = decrease.decrease_text();
        let mut open = Open::message(format!(
            "recursive use of '{}' {reason}. Expected `close {text}` before this use.",
            item.name
        ));
        open.interrupted_at = exhausted.then_some(item.pos);
        open.decrease = Some((item.pos, decrease, text));
        ControlFlow::Break(open)
    }
}
