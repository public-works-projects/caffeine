#![forbid(unsafe_code)]
//! Whole numbers. `truth` alone decides: it multiplies out, adds up and looks
//! at one constant. `plan` works out what to multiply and how often each fact
//! is taken; if it is wrong, `truth` refuses. `tell` explains a refusal.
pub mod fall;
mod inside;
pub mod int;
pub mod plan;
pub mod poly;
mod sum;
pub mod tell;
pub mod truth;

use caffeine_language::syntax::Formula;
use plan::{How, Planner, Trouble};
use poly::Atoms;
use truth::{Question, Refused, Whole, prove, questions};

/// The step needs more work than one line may use.
#[derive(Debug)]
pub struct Exhausted;

/// What a line may still spend.
pub struct Work(pub usize);

impl Work {
    pub fn spend(&mut self, units: usize) -> Result<(), Exhausted> {
        match self.0.checked_sub(units) {
            Some(left) => {
                self.0 = left;
                Ok(())
            }
            None => {
                self.0 = 0;
                Err(Exhausted)
            }
        }
    }
}

/// Whether the facts cannot hold together, or add up to the claim. What is
/// no comparison of whole numbers is left out of the facts.
pub fn follows<'a, 'f>(
    facts: impl Iterator<Item = &'f Formula<'a>>,
    claim: &Formula<'a>,
    whole: Whole<'_, 'a>,
    work: &mut Work,
) -> Result<bool, Exhausted>
where
    'a: 'f,
{
    let mut said = vec![];
    for fact in facts {
        let one = std::slice::from_ref(fact);
        let mut atoms = Atoms::default();
        if questions(one, &Formula::False, whole, &mut atoms, work).is_ok() {
            said.push(fact.clone());
        }
    }
    for claim in [&Formula::False, claim] {
        let mut planner = Planner {
            how: &How::Add,
            facts: &said,
            claim,
            atoms: Atoms::default(),
            trouble: Trouble::default(),
        };
        let find = |question: &Question, atoms: &mut Atoms<'a>, work: &mut Work| {
            planner.find(question, atoms, work)
        };
        match prove(&said, claim, whole, &mut Atoms::default(), work, find) {
            Ok(_) => return Ok(true),
            Err(Refused::Limit) => return Err(Exhausted),
            Err(_) => (),
        }
    }
    Ok(false)
}
