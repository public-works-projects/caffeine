//! Resolve arithmetic evidence against the exact replay prefix.
use super::{BTreeMap, CheckedRow, Pos, Term, UseError};

pub(super) struct Rows<'a> {
    pub(super) premises: &'a BTreeMap<String, Term>,
    pub(super) applications: &'a [Option<Term>],
    pub(super) negated_goal: &'a Term,
    pub(super) derived: &'a BTreeMap<String, CheckedRow>,
}

impl Rows<'_> {
    // R-ARITH-06/06c. A division guard must be public even when a refutation
    // could otherwise use a private hypothesis. Generated branch labels
    // and anonymous facts have no source-level reference.
    pub(super) fn guard(&self, reference: &str, pos: Pos) -> Result<&Term, UseError> {
        let invalid =
            || pos.error("Division working needs a named public fact or an earlier whole use");
        if reference.len() > crate::core::EXPRESSION_NODES {
            return Err(UseError::Limit);
        }
        if reference.is_empty() || reference.starts_with('$') || reference == "@goal" {
            return Err(invalid().into());
        }
        if let Some(index) = reference.strip_prefix('@')
            && (index.starts_with('0') || !index.bytes().all(|b| b.is_ascii_digit()))
        {
            return Err(invalid().into());
        }
        let (term, private) = self.lookup(reference, pos)?;
        if private {
            return Err(invalid().into());
        }
        Ok(term)
    }

    pub(super) fn lookup(&self, reference: &str, pos: Pos) -> Result<(&Term, bool), UseError> {
        super::super::explicit_reference(reference, pos)?;
        let row = if reference == "@goal" {
            Some((self.negated_goal, true))
        } else if let Some(index) = reference.strip_prefix('@') {
            index
                .parse::<usize>()
                .ok()
                .and_then(|i| i.checked_sub(1))
                .and_then(|i| self.applications.get(i))
                .and_then(Option::as_ref)
                .map(|term| (term, false))
        } else {
            match self.derived.get(reference) {
                Some(CheckedRow::Ordinary(term)) => Some((term, false)),
                Some(CheckedRow::Private(term)) => Some((term, true)),
                Some(CheckedRow::Suspended(_) | CheckedRow::Retired) => None,
                None => self.premises.get(reference).map(|term| (term, false)),
            }
        };
        // The budgeted normalizer checks groundness. Never traverse a whole premise per reference.
        row.ok_or_else(|| {
            pos.error(format!(
                "'{reference}' does not name one earlier ground fact in this case"
            ))
            .into()
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const POS: Pos = Pos { line: 1, column: 1 };

    #[test]
    fn only_explicit_public_whole_guards_can_enter_the_rule() {
        // All entries point at the same sentinel. This test isolates visibility.
        let fact = crate::core::Env::default()
            .lower(&crate::syntax::Expr::False, &BTreeMap::new(), POS)
            .unwrap();
        let premises = [
            "prior",
            "$guard.0",
            "$fact.1",
            "retired",
            "suspended",
            "private",
        ]
        .map(|name| (name.to_owned(), fact.clone()))
        .into();
        let derived = BTreeMap::from([
            ("public".into(), CheckedRow::Ordinary(fact.clone())),
            ("private".into(), CheckedRow::Private(fact.clone())),
            ("suspended".into(), CheckedRow::Suspended(fact.clone())),
            ("retired".into(), CheckedRow::Retired),
        ]);
        let rows = Rows {
            premises: &premises,
            applications: &[Some(fact.clone()), None],
            negated_goal: &fact,
            derived: &derived,
        };
        for reference in ["prior", "public", "@1"] {
            assert!(matches!(rows.guard(reference, POS), Ok(term) if term == &fact));
        }
        for reference in [
            "$guard.0",
            "$fact.1",
            "@goal",
            "private",
            "retired",
            "suspended",
            "@2",
            "@+1",
            "@01",
            "@0",
            "@3",
            "",
        ] {
            assert!(rows.guard(reference, POS).is_err(), "{reference}");
        }
    }
}
