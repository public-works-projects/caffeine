//! Conversions between whole and real numbers, as Z3 and the page name them.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Conversion {
    pub(crate) source: &'static str,
    pub(crate) rank: &'static str,
    pub(crate) native: &'static str,
    pub(crate) input: &'static str,
    pub(crate) output: &'static str,
}

const CONVERSIONS: [Conversion; 3] = [
    Conversion {
        source: "toReal",
        rank: "$mixed.real",
        native: "to_real",
        input: "Int",
        output: "Real",
    },
    Conversion {
        source: "floorToInt",
        rank: "$mixed.floor",
        native: "to_int",
        input: "Real",
        output: "Int",
    },
    Conversion {
        source: "isInt",
        rank: "$mixed.is_integer",
        native: "is_int",
        input: "Real",
        output: "Bool",
    },
];

pub(crate) fn source(name: &str) -> Option<Conversion> {
    CONVERSIONS
        .into_iter()
        .find(|conversion| conversion.source == name)
}

pub(crate) fn rank(name: &str) -> Option<Conversion> {
    CONVERSIONS
        .into_iter()
        .find(|conversion| conversion.rank == name)
}
