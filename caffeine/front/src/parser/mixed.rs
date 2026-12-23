//! R-ARITH-08 MR-TYPE. [SMTLIBRealsInts27], :funs and :definition.
//! The three conversions are explicit and have one source rank apiece.
use super::{Kind, Parser};
use caffeine_kernel::syntax::Error;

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

impl Parser<'_> {
    pub(super) fn declared_name(&mut self, label: &str) -> Result<String, Error> {
        if let Kind::Word(name) = self.current().kind
            && caffeine_kernel::syntax::word::reserved(name)
        {
            return Err(self
                .pos()
                .error(format!("'{name}' is a built-in word name")));
        }
        if let Kind::Word(word) = self.current().kind
            && source(word).is_some()
        {
            return Err(self
                .pos()
                .error(format!("'{word}' is a built-in conversion")));
        }
        self.check_ordering_declaration()?;
        self.name(label)
    }
}
