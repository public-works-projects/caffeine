//! R-ARITH-08. [SMTLIBRealsInts27], :funs. Only the three mixed ranks
//! are supported. Z3's same-sort cast overloads have the same kinds.

pub(super) struct Rank {
    pub(super) native: &'static str,
    pub(super) internal: &'static str,
    pub(super) surface: &'static str,
    kind: u64,
    input: &'static str,
    pub(super) output: &'static str,
    alias: &'static str,
}

const RANKS: [Rank; 3] = [
    Rank {
        native: "to_real",
        internal: "$mixed.real",
        surface: "toReal",
        kind: 526,
        input: "Int",
        output: "Real",
        alias: "$caffeine.user.to_real",
    },
    Rank {
        native: "to_int",
        internal: "$mixed.floor",
        surface: "floorToInt",
        kind: 527,
        input: "Real",
        output: "Int",
        alias: "$caffeine.user.to_int",
    },
    Rank {
        native: "is_int",
        internal: "$mixed.is_integer",
        surface: "isInt",
        kind: 528,
        input: "Real",
        output: "Bool",
        alias: "$caffeine.user.is_int",
    },
];

impl Rank {
    pub(super) fn check(&self, inputs: &[String], output: &str) -> Result<(), String> {
        if inputs == [self.input] && output == self.output {
            Ok(())
        } else {
            Err(format!(
                "unsupported snapshot rank for '{}'; expected {} -> {}",
                self.native, self.input, self.output
            ))
        }
    }
}

pub(super) fn by_source(head: &str) -> Option<&'static Rank> {
    RANKS.iter().find(|rank| rank.surface == head)
}

pub(super) fn by_internal(head: &str) -> Option<&'static Rank> {
    RANKS.iter().find(|rank| rank.internal == head)
}

pub(super) fn native(head: &str) -> bool {
    RANKS.iter().any(|rank| rank.native == head)
}

pub(super) fn captured(head: &str, kind: u64) -> Result<Option<&'static Rank>, String> {
    if let Some(rank) = RANKS
        .iter()
        .find(|rank| rank.native == head || rank.kind == kind)
    {
        if rank.native == head && rank.kind == kind {
            return Ok(Some(rank));
        }
        return Err(format!(
            "invalid mixed arithmetic snapshot kind {kind} for '{head}'"
        ));
    }
    Ok(None)
}

pub(super) fn check_declared_name(head: &str) -> Result<(), String> {
    if native(head) {
        return Err(format!(
            "snapshot declaration '{head}' collides with a native mixed arithmetic operator"
        ));
    }
    Ok(())
}

pub(super) fn surface_alias(raw: &str) -> Option<&'static str> {
    RANKS
        .iter()
        .find(|rank| rank.alias == raw)
        .map(|rank| rank.native)
}

pub(super) fn solver_alias(surface: &str) -> Option<&'static str> {
    RANKS
        .iter()
        .find(|rank| rank.native == surface)
        .map(|rank| rank.alias)
}
