//! Parsed source. Every declaration and proof is untrusted input to the kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Pos {
    pub line: usize,
    pub column: usize,
}

#[derive(Clone, Debug)]
pub struct Error {
    pub pos: Pos,
    pub message: String,
}

impl Pos {
    pub fn error(self, message: impl Into<String>) -> Error {
        Error {
            pos: self,
            message: message.into(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Param {
    pub name: String,
    pub sort: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Constructor {
    pub name: String,
    pub fields: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Expr {
    Name(String),
    App(String, Vec<Expr>),
    Eq(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    Imp(Box<Expr>, Box<Expr>),
    Forall(Param, Box<Expr>),
    False,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Equation {
    pub pos: Pos,
    pub lhs: Expr,
    pub rhs: Expr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decl {
    pub sort_params: Vec<String>,
    pub pos: Pos,
    pub name: String,
    pub kind: DeclKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeclKind {
    Sort,
    Function(Vec<String>, String), // Predicates return Bool.
    Data(Vec<Constructor>),
    Def(Vec<Param>, String, Vec<Equation>),
    Axiom(Vec<Param>, Expr),
    Theorem {
        params: Vec<Param>,
        requires: Vec<(String, Expr)>,
        goal: Expr,
        proof: Proof,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    pub pos: Pos,
    pub kind: ProofKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofKind {
    Measured {
        measure: Measure,
        proof: Box<Proof>,
    },
    Match {
        var: String,
        cases: Vec<Case>,
        /// A bare close following the split covers each still-open arm.
        close: bool,
    },
    Guarded {
        prefix: Vec<ProofLine>,
        test: BranchTest,
        arms: Vec<GuardArm>,
        close: bool,
    },
    Todo,
    Close {
        lines: Vec<ProofLine>,
        complete: bool,
    },
    Induction {
        var: String,
        cases: Vec<Case>,
        /// A bare close following the split covers each still-open arm.
        close: bool,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BranchTest {
    If(Expr),
    /// One expression per tested arm. The last arm is the default.
    Cases(Vec<Expr>),
    Compare {
        left: Box<Expr>,
        right: Box<Expr>,
        order: Vec<Comparison>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Comparison {
    Less,
    Equal,
    Greater,
}

impl Comparison {
    pub fn name(self) -> &'static str {
        match self {
            Self::Less => "Less",
            Self::Equal => "Equal",
            Self::Greater => "Greater",
        }
    }
}

impl BranchTest {
    /// Replay forks one path per test and a final default.
    pub const MAX_TESTS: usize = 64;

    pub fn case_name(index: usize) -> String {
        format!("case {}", index + 1)
    }

    /// Stable display paths use position, even for repeated tests.
    pub fn arm_name(&self, index: usize) -> Option<String> {
        match self {
            Self::If(_) => ["if", "else"].get(index).map(|s| (*s).into()),
            Self::Cases(tests) if index < tests.len() => Some(Self::case_name(index)),
            Self::Cases(tests) if index == tests.len() => Some("_".into()),
            Self::Cases(_) => None,
            Self::Compare { order, .. } => order.get(index).map(|tag| tag.name().into()),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GuardArm {
    pub pos: Pos,
    pub proof: Proof,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Use {
    pub pos: Pos,
    pub name: String,
    pub args: Vec<Expr>,
    pub witnesses: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Case {
    pub pos: Pos,
    pub constructor: String,
    pub fields: Vec<String>,
    pub hypotheses: Vec<String>,
    pub proof: Proof,
}

mod applied;
pub mod division;
pub use applied::Applied;

mod measure;
pub use measure::{Level, Measure};

impl Proof {
    /// Enumerate authored calls once, including the shared prefix. The
    /// scheduler and frontend must agree on which labels are hypotheses.
    /// Replay separately validates every arm shape and local binding.
    pub fn visit_lines<'p>(&'p self, mut visit: impl FnMut(&'p [ProofLine], &[String])) {
        match &self.body().kind {
            ProofKind::Close { lines, .. } => visit(lines, &[]),
            ProofKind::Induction { cases, .. } | ProofKind::Match { cases, .. } => {
                for case in cases {
                    if let ProofKind::Close { lines, .. } = &case.proof.kind {
                        visit(lines, &case.hypotheses);
                    }
                }
            }
            ProofKind::Guarded { prefix, arms, .. } => {
                visit(prefix, &[]);
                for arm in arms {
                    if let ProofKind::Close { lines, .. } = &arm.proof.kind {
                        visit(lines, &[]);
                    }
                }
            }
            ProofKind::Todo | ProofKind::Measured { .. } => {}
        }
    }

    pub fn body(&self) -> &Proof {
        match &self.kind {
            ProofKind::Measured { proof, .. } => proof,
            _ => self,
        }
    }
}

/// Replay in vector order. Positions are diagnostic metadata only.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofLine {
    Use(Use),
    Arithmetic(ArithmeticStep),
    Check { pos: Pos, statement: Expr },
}

impl ProofLine {
    pub fn as_use(&self) -> Option<&Use> {
        match self {
            Self::Use(item) => Some(item),
            _ => None,
        }
    }

    pub fn as_use_mut(&mut self) -> Option<&mut Use> {
        match self {
            Self::Use(item) => Some(item),
            _ => None,
        }
    }
}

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
    Lin(Vec<(String, String)>),
    Round(String, String),
    Cast(String),
    Tighten(String),
    FloorBounds,
    FloorUnique(String, String),
    Product(String, String),
    Square(Expr),
    Scale(String, Expr),
    Antisymm(String, String),
    Division(Box<DivisionStep>),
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
    Quotient(String, String),
    Remainder(String, String),
}

impl ArithmeticStep {
    /// An inserted statement check would change the target of this reference.
    pub fn references_goal(&self) -> bool {
        use ArithmeticRule as A;
        match &self.rule {
            A::Norm | A::Square(_) | A::FloorBounds => false,
            A::Cast(name) | A::Tighten(name) => name == "@goal",
            A::FloorUnique(a, b) => a == "@goal" || b == "@goal",
            A::Division(e) => e.guard.as_deref() == Some("@goal"),
            A::Lin(pairs) => pairs.iter().any(|(_, name)| name == "@goal"),
            A::Round(name, _) | A::Scale(name, _) => name == "@goal",
            A::Product(a, b) | A::Antisymm(a, b) => a == "@goal" || b == "@goal",
        }
    }
}
