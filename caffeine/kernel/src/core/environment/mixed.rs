//! R-ARITH-08. [SMTLIBRealsInts27], Reals_Ints 2.7, :funs and
//! :definition. The three source operations preserve their ranked heads.

pub(in crate::core) struct Rank {
    head: &'static str,
    pub(in crate::core) source: &'static str,
    pub(super) input: &'static str,
    pub(super) output: &'static str,
}

const RANKS: [Rank; 3] = [
    Rank {
        head: "$mixed.real",
        source: "toReal",
        input: "Int",
        output: "Real",
    },
    Rank {
        head: "$mixed.floor",
        source: "floorToInt",
        input: "Real",
        output: "Int",
    },
    Rank {
        head: "$mixed.is_integer",
        source: "isInt",
        input: "Real",
        output: "Bool",
    },
];

pub(in crate::core) fn rank(head: &str) -> Option<&'static Rank> {
    RANKS.iter().find(|rank| rank.head == head)
}

pub(super) fn reserved_source(name: &str) -> bool {
    RANKS.iter().any(|rank| rank.source == name)
}

pub(super) fn reserved_rank(name: &str) -> bool {
    name == "$mixed" || name.starts_with("$mixed.")
}

#[cfg(test)]
mod tests;
