//! Each proof has its own answer. A mistake stops the proof that it is in,
//! and the walk goes on behind it. What cites a statement whose proof failed
//! is still judged, but `standing` never lists it, so it counts only once
//! that proof does. A mistake in a declaration stops the walk: nobody can
//! say what the lines below it mean.
//! Compare [BarrasTankinkTassi2015] §2.1: an error does not leave the proof
//! that it is in. Adapted: whoever cites the broken proof waits for it.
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
        let end = self
            .read(source, seen)
            .map_err(|error| self.stop(error, seen));
        // Also if the walk stopped early.
        self.blame_later(seen);
        if let Err(error) = self.blame_circles(seen) {
            self.stop(error, seen);
        }
        if self.first.is_none()
            && let Ok(end) = end
            && let Err(error) = self.complete(end)
        {
            self.stop(error, seen);
        }
        if let Err(error) = self.audit() {
            seen(self, &error);
            return Err(error);
        }
        self.first.clone().map_or(Ok(()), Err)
    }

    fn stop(&mut self, error: Diagnostic, seen: Seen<'_, 'a>) {
        self.stopped.get_or_insert_with(|| error.clone());
        self.fault(error, seen);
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
        let name = p.proof_at(place);
        if self.needless(name) {
            return Self::pass(p, place);
        }
        p.begin_proof();
        let result = self.proof(p, start);
        if let Some(proof) = self.proofs.get_mut(count) {
            // Nothing asks this proof any more, and its judge can be large.
            proof.core = Default::default();
        }
        let Err(mut error) = result else {
            return Ok(());
        };
        match self.lacks(p, &error) {
            Some(name) => {
                error.status = "open";
                error.message = format!(
                    "`{name}` may be declared further down, where the file could not be read. \
                     This proof waits for it"
                );
            }
            None => self.fault(error.clone(), seen),
        }
        let passed = Self::pass(p, place);
        if let Some(proof) = self.proofs.get_mut(count) {
            proof.error = Some(error);
        } else {
            let span = p.through(start);
            self.broken.push(Broken { name, span, error });
        }
        if let Some(spec) = self.book.specs.get(name) {
            self.book.unfinished.insert(spec.name);
        }
        passed
    }

    fn pass(p: &mut Reader<'a>, place: usize) -> Result<()> {
        match p.pass_proof(place) {
            Some(span) => fail(
                "invalid",
                span,
                "The braces of the proof above do not match, so it is unclear where it ends. \
                 Nothing from here on was checked",
            ),
            None => Ok(()),
        }
    }

    /// A name that is used up to this mistake and may be declared where the
    /// file could not be read. Then nobody can say yet that it is a mistake.
    pub(super) fn lacks(&self, p: &Reader<'a>, error: &Diagnostic) -> Option<&'a str> {
        let (place, below) = self.unread.as_ref()?;
        let known = |name| {
            let named = self
                .proofs
                .last()
                .filter(|proof| proof.span.contains(&error.span.start));
            let params = named.map(|proof| &self.book.specs[proof.name].params);
            self.book.signature.taken(name)
                || params.is_some_and(|all| all.iter().any(|one| one.name == name))
        };
        p.words_up_to(error.span.end, *place)
            .find(|name| below.contains(name) && !known(name))
    }

    /// What a proof of this statement may cite: all that stands without it,
    /// once each statement that has no proof or only failed ones is put right.
    /// One that failed beside a good one changes nothing.
    pub(super) fn usable(&self, name: &str) -> Names<'a> {
        let mut hoped = self.book.standing.clone();
        for failed in &self.book.unfinished {
            if !self.book.standing.proved(failed) {
                hoped.prove(failed, Names::new());
            }
        }
        for spec in self.not_started() {
            hoped.prove(spec.name, Names::new());
        }
        hoped.without(Some(name))
    }

    /// Of two proofs that lean on each other the later one is to blame.
    pub(super) fn blame_later(&mut self, seen: Seen<'_, 'a>) {
        for (at, span, message) in std::mem::take(&mut self.later) {
            self.blame(at, span, message, seen);
        }
    }

    fn blame(&mut self, at: usize, span: Span, message: String, seen: Seen<'_, 'a>) {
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
            self.book.unfinished.insert(proof.name);
        }
    }

    // The names alone say who rests on whom only while each statement has one
    // proof. With several, ask again by the proofs that count.
    fn blame_circles(&mut self, seen: Seen<'_, 'a>) -> Result<()> {
        let mut names = Names::new();
        let all = self.proofs.iter().map(|proof| proof.name);
        let several = all
            .chain(self.broken.iter().map(|proof| proof.name))
            .filter(|name| !names.insert(name))
            .count();
        if several == 0 {
            return Ok(());
        }
        let turning = self.book.standing.turning();
        for at in (0..self.proofs.len()).rev() {
            let (name, span) = (self.proofs[at].name, self.proofs[at].span.clone());
            if !self.proofs[at].checked || !turning.contains(name) {
                continue;
            }
            self.charge(self.book.standing.work(), span)?;
            let usable = self.usable(name);
            let standing = &self.book.standing;
            let group = standing.group(name);
            let bad = self.proofs[at].named.iter().find(|(used, _)| {
                **used != name
                    && !usable.contains(*used)
                    && group.is_none_or(|group| !group.contains(*used))
                    && standing.leads(used, name)
            });
            if let Some((used, span)) = bad {
                let message = format!(
                    "`{used}` rests on `{name}`. `{name}` cannot be used in a proof of `{name}`"
                );
                let span = span.clone();
                self.blame(at, span, message, seen);
            }
        }
        Ok(())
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
                "spec t{at} {{ P }}\nproof t{at} {{ P by t{}\ndone }}\n",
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
