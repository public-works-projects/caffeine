//! What a statement assumes, checked again from the text. The names after
//! `by` are read without judging a line, so a use that was not recorded
//! shows here. Then nothing counts as proved.
//! Local derivation: a list of assumptions is long enough if, for some proof
//! of the statement, it has all that each cited statement assumes.
use super::*;
use crate::standing::{Names, Standing};

impl<'a> Program<'a> {
    pub(super) fn audit(&mut self) -> Result<()> {
        let Some(span) = self.unrecorded() else {
            return Ok(());
        };
        self.book.standing = Standing::default();
        let fault = Diagnostic {
            status: "unsupported",
            span,
            message:            "Caffeine found a mistake of its own: what this proof cites does not fit what it is \
             said to assume. Nothing in this file counts as proved. Please report it"
                .into(),
        };
        for proof in &mut self.proofs {
            proof.checked = false;
            proof.error.get_or_insert_with(|| fault.clone());
        }
        Err(fault)
    }

    // The first proof whose text and record do not fit.
    fn unrecorded(&self) -> Option<Span> {
        let checked = || self.proofs.iter().filter(|proof| proof.checked);
        for proof in checked() {
            let named = proof.named.keys().filter(|name| **name != proof.name);
            if !named.eq(&proof.dependencies) {
                return Some(proof.span.clone());
            }
        }
        let standing = self.book.standing.stands();
        let fits = |proof: &Proof<'a>, assumed: &Names<'a>| {
            let mut named = proof.named.keys().filter(|name| **name != proof.name);
            named.all(|name| {
                let below = standing.get(name);
                below.is_some_and(|below| below.is_subset(assumed))
            })
        };
        for (name, assumed) in &standing {
            if let Some(proofs) = self.book.by_definition.get(name)
                && crate::standing::rests_on(&standing, proofs).as_ref() == Some(assumed)
            {
                continue;
            }
            let mut own = checked().filter(|proof| proof.name == *name).peekable();
            let first = own.peek().map(|proof| proof.span.clone());
            let postulated = self.book.standing.postulated(name) && first.is_none();
            let good = match postulated {
                true => assumed.contains(name),
                false => own.any(|proof| fits(proof, assumed)),
            };
            if !good {
                return Some(first.unwrap_or(0..0));
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SOURCE: &str = "data N { Z, S(prev: N) } postulate spec bad { false }
        spec a(n: N) { false } spec b(n: N) { false } spec c { false }
        proof a { decreases n rank 1\nfalse by b(n)\ndone }
        proof b { decreases n
        match n { S(k) { false by a(k) } Z { false by bad() } }\ndone }
        proof c { false by a(Z)\ndone }";

    // Each citation in turn is left out of the record.
    #[test]
    fn a_use_that_is_not_recorded_is_an_error() {
        let source = SOURCE.replace("bad()", "bad");
        for at in 0..3 {
            let mut program = Program::default();
            assert!(program.run(&source).is_ok());
            assert!(program.audit().is_ok());
            let name = program.proofs[at].name;
            let lost = program.proofs[at].dependencies.pop_last().unwrap();
            assert!(program.audit().is_err(), "{name} without {lost}");
            assert!(program.proofs.iter().all(|proof| !proof.checked));
        }
    }

    // The record is right, but what follows from it is not.
    #[test]
    fn a_wrong_list_of_assumptions_is_an_error() {
        let source = SOURCE.replace("bad()", "bad");
        for at in 0..3 {
            let mut program = Program::default();
            assert!(program.run(&source).is_ok());
            let mut standing = Standing::default();
            standing.postulate("bad");
            standing.groups.clone_from(&program.book.standing.groups);
            for (i, proof) in program.proofs.iter().enumerate() {
                let mut cited = proof.dependencies.clone();
                if i == at {
                    cited.clear();
                }
                standing.prove(proof.name, cited);
            }
            program.book.standing = standing;
            // Without its citation of `b`, `a` still shares what `b` assumes.
            assert_eq!(program.audit().is_ok(), at == 0);
        }
    }
}
