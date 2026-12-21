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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Param {
    pub name: String,
    pub sort: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Constructor {
    pub name: String,
    pub fields: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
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
    Close {
        uses: Vec<Use>,
        complete: bool,
    },
    // Groups are interpreted by the kernel using the type of the head.
    Apply(String, Vec<Vec<Proof>>),
    Refl,
    OrLeft(Box<Proof>),
    OrRight(Box<Proof>),
    Fun(Vec<String>, Box<Proof>),
    Congr(String, Vec<Option<Expr>>, Vec<Proof>),
    Block(Vec<(String, Proof)>, Box<Proof>),
    Induction {
        var: String,
        generalizing: Vec<String>,
        cases: Vec<Case>,
    },
    Auto {
        start: usize,
        end: usize,
        hints: Vec<Hint>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Use {
    pub pos: Pos,
    pub name: String,
    pub args: Vec<Expr>,
    pub witnesses: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Hint {
    Use(String),
    Trigger {
        lemma: String,
        params: Vec<String>,
        pattern: Expr,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Case {
    pub pos: Pos,
    pub constructor: String,
    pub fields: Vec<String>,
    pub hypotheses: Vec<String>,
    pub proof: Proof,
}
