//! R-TERM-04 TERM-WHOLE, local rule Scope.lean Available.sound.
//! Only a committed statement occurrence licenses a nonstructural call.
//! Neither the current target nor a proof of just one component counts.
use super::{Open, Term, Use};
use crate::core::arithmetic::Lookup;

#[derive(Clone, Default)]
pub(super) struct Claims {
    earlier: Vec<Term>,
    lookup: Lookup,
}

impl Claims {
    pub(super) fn commit(&mut self, claim: &Term) {
        self.earlier.push(claim.clone());
    }

    pub(super) fn blocked(&mut self, item: &Use, decrease: Term) -> Option<Open> {
        let (reason, exhausted) = match self.lookup.matches(&self.earlier, &decrease) {
            Ok(true) => return None,
            Ok(false) => ("needs an earlier proof of its whole decrease", false),
            Err(_) => ("exceeded the decrease comparison budget", true),
        };
        let text = decrease.decrease_text();
        let mut open = Open::message(format!(
            "recursive use of '{}' {reason}. Expected `close {text}` before this use.",
            item.name
        ));
        open.interrupted_at = exhausted.then_some(item.pos);
        open.decrease = Some((item.pos, decrease, text));
        Some(open)
    }
}
