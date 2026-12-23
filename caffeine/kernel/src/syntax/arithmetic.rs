use super::{Expr, Pos, division};

/// Untrusted working submitted at this point in the proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArithmeticStep {
    pub pos: Pos,
    pub name: String,
    pub conclusion: Expr,
    pub rule: ArithmeticRule,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ArithmeticRule {
    Norm,
    Word,
    Lin(Vec<(String, String)>),
    Round(String, String),
    Cast(String),
    Tighten(String),
    FloorBounds,
    Integral,
    IntegralFrom(String),
    Split(Box<IntegerSplit>),
    FloorUnique(String, String),
    Product(String, String),
    Square(Expr),
    Scale(String, Expr),
    Antisymm(String, String),
    Division(Box<DivisionStep>),
}

/// Two folds, each checked against the same outer context. Only the
/// local guard changes between sides of the integer threshold.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntegerSplit {
    pub variable: String,
    pub threshold: String,
    pub left: Vec<(String, String)>,
    pub right: Vec<(String, String)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DivisionStep {
    pub convention: division::Convention,
    pub law: DivisionLaw,
    pub dividend: Expr,
    pub divisor: Expr,
    /// An earlier public fact establishing the divisor's sign or nonzero status.
    pub guard: Option<String>,
}

/// Both value selectors carry the same ordered (quotient, remainder) witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DivisionLaw {
    Identity,
    Lower,
    Upper,
    ZeroQuotient,
    ZeroRemainder,
    Quotient(String, String),
    Remainder(String, String),
}

impl ArithmeticStep {
    /// An inserted statement check would change the target of this reference.
    pub fn references_goal(&self) -> bool {
        use ArithmeticRule as A;
        match &self.rule {
            A::Norm | A::Word | A::Square(_) | A::FloorBounds | A::Integral => false,
            A::IntegralFrom(name) => name == "@goal",
            A::Split(step) => step
                .left
                .iter()
                .chain(&step.right)
                .any(|(_, name)| name == "@goal"),
            A::Cast(name) | A::Tighten(name) => name == "@goal",
            A::FloorUnique(a, b) => a == "@goal" || b == "@goal",
            A::Division(e) => e.guard.as_deref() == Some("@goal"),
            A::Lin(pairs) => pairs.iter().any(|(_, name)| name == "@goal"),
            A::Round(name, _) | A::Scale(name, _) => name == "@goal",
            A::Product(a, b) | A::Antisymm(a, b) => a == "@goal" || b == "@goal",
        }
    }
}
