//! What the judge hands out for each thing it accepts. A row that is not a
//! supposition, a part of a row or a display of one cannot be recorded
//! without it, and only the judge can make it.

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Approval(());

impl Approval {
    pub(super) fn grant() -> Option<Self> {
        #[cfg(test)]
        if deaf::now() {
            return None;
        }
        Some(Self(()))
    }
}

/// A judge that accepts nothing at one chosen step. Whatever still passes
/// there was not judged.
#[cfg(test)]
pub(crate) mod deaf {
    use std::cell::{Cell, RefCell};

    thread_local! {
        static STEP: Cell<Option<usize>> = const { Cell::new(None) };
        static STEPS: RefCell<Vec<&'static str>> = const { RefCell::new(vec![]) };
    }

    pub fn now() -> bool {
        STEPS.with_borrow(|steps| STEP.get().is_some_and(|at| at + 1 == steps.len()))
    }

    /// Called at each step that could accept something.
    pub fn step(kind: &'static str) {
        STEPS.with_borrow_mut(|steps| steps.push(kind));
    }

    /// Check with a judge that is deaf at one step. Also give all steps.
    pub fn run<T>(at: Option<usize>, check: impl FnOnce() -> T) -> (T, Vec<&'static str>) {
        STEPS.take();
        STEP.set(at);
        let result = check();
        STEP.set(None);
        (result, STEPS.take())
    }
}
