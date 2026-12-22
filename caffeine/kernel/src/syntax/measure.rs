use super::Expr;

/// Indexes refer to the statement parameters in declaration order. A rank
/// breaks ties between members of the same recursion group.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Measure {
    pub levels: Vec<Level>,
    pub rank: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Level {
    Param(usize),
    Integer(Expr),
    Max(Vec<usize>),
    Min(Vec<usize>),
    Multiset(Vec<usize>),
}

impl Level {
    pub fn indices(&self) -> &[usize] {
        match self {
            Self::Integer(_) => &[],
            Self::Param(i) => std::slice::from_ref(i),
            Self::Max(v) | Self::Min(v) | Self::Multiset(v) => v,
        }
    }
}

impl Measure {
    pub fn single(index: usize) -> Self {
        Self {
            levels: vec![Level::Param(index)],
            rank: 0,
        }
    }

    pub fn indices(&self) -> Vec<usize> {
        self.levels
            .iter()
            .flat_map(|level| level.indices().iter().copied())
            .collect()
    }
}
