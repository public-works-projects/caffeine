//! Whether the lines of a definition give one answer for each input.
use super::*;

// Two forms for one value. Then there is nothing to ask.
fn apart(one: &[Shape], other: &[Shape]) -> bool {
    one.iter().zip(other).any(|pair| match pair {
        (Shape::Form(a, one), Shape::Form(b, other)) => a != b || apart(one, other),
        _ => false,
    })
}

impl<'a> Book<'a> {
    // [KraussFunctionsTutorial] "Avoiding automatic pattern splitting": two
    // lines may match one input if their answers are equal, one question for
    // each pair. Adapted: the equality is forced from the headings and the
    // conditions, and the lines themselves may not be used. That one function
    // then fits all lines is a local derivation, see `shrink`: neither the
    // tutorial nor [CockxEtAl2014] §5, Prop. 2, has such conditions. The latter
    // is about rewriting, and may use the lines themselves.
    pub(super) fn agree(&self, p: &Reader<'a>, body: &Body<'a>, work: &mut usize) -> Result<()> {
        let plain = body.entries.iter().filter(|entry| !entry.otherwise);
        let plain: Vec<_> = plain.collect();
        for (at, later) in plain.iter().enumerate() {
            for earlier in &plain[..at] {
                let Some(claim) = earlier.answer.agrees(&later.answer) else {
                    continue;
                };
                if apart(&earlier.shapes, &later.shapes) {
                    continue;
                }
                let both: Vec<_> = earlier.guard.iter().chain(&later.guard).collect();
                let forms = &self.signature.forms;
                let found = ask(later.span.clone(), work, |work| {
                    Core::follows(forms, &both, &claim, work)
                })?;
                if !found {
                    let [one, two] = [earlier, later].map(|entry| p.line_of(entry.span.start));
                    return fail(
                        "invalid",
                        later.span.clone(),
                        format!(
                            "Lines {one} and {two} can both apply, and it does not follow that \
                             they agree: {} and {}. Write `else` in front of line {two}, and of \
                             every line below it",
                            earlier.answer, later.answer
                        ),
                    );
                }
            }
        }
        Ok(())
    }
}
