use crate::syntax::Error;

/// The first failure encountered while checking the selected declaration prefix.
#[derive(Clone, Debug)]
pub enum CheckFailure {
    /// The input failed kernel validation.
    Rejected(Error),
    /// A valid proof context whose submitted proof did not close.
    Open(OpenGoal),
}

impl CheckFailure {
    /// The position and message used by the original checking API.
    pub fn error(&self) -> &Error {
        match self {
            Self::Rejected(error) => error,
            Self::Open(goal) => &goal.error,
        }
    }

    /// Drop structured information and return the original diagnostic.
    pub fn into_error(self) -> Error {
        match self {
            Self::Rejected(error) => error,
            Self::Open(goal) => goal.error,
        }
    }

    pub(crate) fn in_declaration(mut self, name: &str) -> Self {
        let qualify = |error: &mut Error| {
            error.message = format!("in '{name}': {}", error.message);
        };
        match &mut self {
            Self::Rejected(error) => qualify(error),
            Self::Open(goal) => {
                qualify(&mut goal.error);
                for arm in &mut goal.other_arms {
                    qualify(&mut arm.error);
                }
            }
        }
        self
    }
}

impl From<Error> for CheckFailure {
    fn from(error: Error) -> Self {
        Self::Rejected(error)
    }
}

/// An open goal and its source location.
#[derive(Clone, Debug)]
pub struct OpenGoal {
    pub error: Error,
    pub theorem: String,
    pub case: Option<String>,
    /// Available when a Boolean assignment survives the ground check.
    pub assignment: Option<Box<GroundAssignment>>,
    /// Other open arms in source order.
    pub other_arms: Vec<OpenArm>,
}

/// Another arm that remained open while checking the same proof.
#[derive(Clone, Debug)]
pub struct OpenArm {
    pub error: Error,
    pub case: Option<String>,
    pub assignment: Option<GroundAssignment>,
}

/// Display data from the retained ground constraints. Source-level validity
/// is determined separately by independent replay.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroundAssignment {
    /// Observed Boolean values, in the same order as the textual diagnostic.
    pub values: Vec<GroundValue>,
    pub partial_datatypes: bool,
    /// More observed Boolean values were available than could be displayed.
    pub truncated: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroundValue {
    /// A rendered Caffeine formula in the current proof context.
    pub term: String,
    pub value: bool,
}
