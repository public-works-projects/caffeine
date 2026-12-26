//! A statement with many lines, such as a function with thirty cases, is cited
//! for one of them. Local derivation: a line whose condition cannot hold here
//! says nothing here, so the judge is asked with the other lines first. They
//! are a part of what the statement says, so what follows from them follows
//! from it. The case that is meant then costs what its own conditions cost.
use super::*;

// A statement with fewer lines is cheap enough as it stands.
const LINES: usize = 8;

// How many lines it has, and all conditions around them.
fn conditions<'f, 'a>(says: &'f Formula<'a>, out: &mut Vec<&'f Formula<'a>>) -> usize {
    match says {
        Formula::And(parts) => parts.iter().map(|part| conditions(part, out)).sum(),
        Formula::Implies(guard, tail) => {
            each(guard, out);
            conditions(tail, out)
        }
        _ => 1,
    }
}

fn each<'f, 'a>(guard: &'f Formula<'a>, out: &mut Vec<&'f Formula<'a>>) {
    match guard {
        Formula::And(parts) => parts.iter().for_each(|part| each(part, out)),
        _ => out.push(guard),
    }
}

// The lines that are left without those conditions, in the same order as
// they were found.
fn without<'a>(says: &Formula<'a>, out: &mut impl Iterator<Item = bool>) -> Option<Formula<'a>> {
    match says {
        Formula::And(parts) => {
            let left = parts.iter().map(|part| without(part, out));
            let left: Vec<_> = left.collect::<Vec<_>>().into_iter().flatten().collect();
            caffeine_language::read::all(left)
        }
        Formula::Implies(guard, tail) => {
            let mut own = vec![];
            each(guard, &mut own);
            let gone = out.take(own.len()).filter(|gone| *gone).count() > 0;
            let tail = without(tail, out)?;
            (!gone).then(|| Formula::Implies(guard.clone(), Box::new(tail)))
        }
        _ => Some(says.clone()),
    }
}

impl<'a> Proof<'a> {
    // None if it is short, if nothing can be left out, or if nothing is left.
    pub(super) fn narrow(
        &mut self,
        says: &Formula<'a>,
        target: &Formula<'a>,
        work: &mut usize,
    ) -> Option<Formula<'a>> {
        let mut tests = vec![];
        if conditions(says, &mut tests) < LINES {
            return None;
        }
        let mut gone = vec![true; tests.len()];
        for leaf in self.leaves() {
            let found = self.with_core(|_, core| core.excluded(leaf, target, &tests, work));
            for (gone, found) in gone.iter_mut().zip(found.ok()?) {
                *gone &= found;
            }
        }
        let any = gone.contains(&true);
        without(says, &mut gone.into_iter()).filter(|_| any)
    }
}
