//! Each proof has its own answer. A mistake stops the proof that it is in,
//! and the walk goes on behind it. What cites a statement whose proof failed
//! is still judged, but `standing` never lists it, so it counts only once
//! that proof does. A mistake in a declaration stops the walk: nobody can
//! say what the lines below it mean.
use super::*;
use crate::standing::Names;

/// A proof that failed before its first line.
pub struct Broken<'a> {
    pub name: &'a str,
    pub span: Span,
    pub error: Diagnostic,
}

/// Is shown the walk as it stands at the first mistake.
pub type Seen<'s, 'a> = &'s mut dyn FnMut(&Program<'a>, &Diagnostic);

impl<'a> Program<'a> {
    /// Read a file. The answer is its first mistake.
    pub fn run(&mut self, source: &'a str) -> Result<()> {
        self.walk(source, &mut |_, _| ())
    }

    pub fn walk(&mut self, source: &'a str, seen: Seen<'_, 'a>) -> Result<()> {
        if let Err(error) = self.read(source, seen) {
            self.stopped = Some(error.clone());
            self.fault(error, seen);
        }
        // Also if the walk stopped early.
        self.blame_later(seen);
        if let Err(error) = self.audit() {
            seen(self, &error);
            return Err(error);
        }
        self.first.clone().map_or(Ok(()), Err)
    }

    pub(super) fn fault(&mut self, error: Diagnostic, seen: Seen<'_, 'a>) {
        if self.first.is_none() {
            seen(self, &error);
            self.first = Some(error);
        }
    }

    /// One proof, whatever comes of it. Only when it hides where the next
    /// one begins is this an error.
    pub(super) fn each(&mut self, p: &mut Reader<'a>, seen: Seen<'_, 'a>) -> Result<()> {
        let (place, count) = (p.place(), self.proofs.len());
        let start = p.here().start;
        p.begin_proof();
        let result = self.proof(p, start);
        if let Some(proof) = self.proofs.get_mut(count) {
            // Nothing asks this proof any more, and its judge can be large.
            proof.core = Default::default();
        }
        let Err(error) = result else {
            return Ok(());
        };
        self.fault(error.clone(), seen);
        p.go(place + 1);
        let name = p.current();
        let unclear = p.pass_proof(place);
        if let Some(proof) = self.proofs.get_mut(count) {
            proof.error = Some(error);
        } else {
            let span = p.through(start);
            self.broken.push(Broken { name, span, error });
        }
        if let Some(spec) = self.book.specs.get(name) {
            self.book.unfinished.insert(spec.name);
        }
        match unclear {
            Some(span) => fail(
                "invalid",
                span,
                "The braces of the proof above do not match, so it is unclear where it ends. \
                 Nothing from here on was checked",
            ),
            None => Ok(()),
        }
    }

    /// What a proof of this statement may cite: all that stands without it,
    /// once each proof that failed is put right.
    pub(super) fn usable(&self, name: &str) -> Names<'a> {
        let mut hoped = self.book.standing.clone();
        for failed in &self.book.unfinished {
            hoped.prove(failed, Names::new());
        }
        hoped.without(Some(name))
    }

    /// Of two proofs that lean on each other the later one is to blame.
    pub(super) fn blame_later(&mut self, seen: Seen<'_, 'a>) {
        for (at, span, message) in std::mem::take(&mut self.later) {
            let error = Diagnostic {
                status: "invalid",
                span,
                message,
            };
            self.fault(error.clone(), seen);
            let proof = &mut self.proofs[at];
            if proof.checked {
                proof.checked = false;
                proof.error = Some(error);
                let standing = &mut self.book.standing;
                standing.withdraw(proof.name, &proof.dependencies);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Working out what each proof may cite counts, but not in the proofs.
    #[test]
    fn a_long_chain_of_proofs_counts() {
        let mut source = String::from("predicate P postulate spec t0 { P }\n");
        for at in 1..=400 {
            source += &format!(
                "spec t{at} {{ P }}\nproof t{at} {{ P by t{}\nclose }}\n",
                at - 1
            );
        }
        let mut program = Program::default();
        assert!(program.run(&source).is_ok());
        let whole = caffeine_propagator::PROOF;
        let taken = whole - program.left.unwrap();
        assert!((400 * 400..whole / 4).contains(&taken), "{taken}");
        let least = program.proofs.iter().map(|proof| proof.work).min();
        assert!(whole - least.unwrap() < 10_000);
    }
}
