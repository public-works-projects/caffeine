//! [SMTLIBInts27] Ints 2.7, :funs and :definition. Preserve the native
//! Euclidean ranks independently of any same-spelled source functions.

struct Rank {
    native: &'static str,
    internal: &'static str,
    surface: &'static str,
    kind: u64,
}

const RANKS: [Rank; 2] = [
    Rank {
        native: "div",
        internal: "$int.div",
        surface: "divEuclid",
        kind: 523, // Z3_OP_IDIV
    },
    Rank {
        native: "mod",
        internal: "$int.mod",
        surface: "remEuclid",
        kind: 525, // Z3_OP_MOD
    },
];

pub(super) fn head(operator: &str) -> Option<&'static str> {
    RANKS
        .iter()
        .find(|rank| rank.native == operator)
        .map(|rank| rank.internal)
}

pub(super) fn operator(head: &str) -> Option<&'static str> {
    RANKS
        .iter()
        .find(|rank| rank.internal == head)
        .map(|rank| rank.native)
}

pub(super) fn surface(head: &str) -> Option<&'static str> {
    RANKS
        .iter()
        .find(|rank| rank.internal == head)
        .map(|rank| rank.surface)
}

pub(super) fn source_head(surface: &str) -> Option<&'static str> {
    RANKS
        .iter()
        .find(|rank| rank.surface == surface)
        .map(|rank| rank.internal)
}

pub(super) fn reserved(surface: &str) -> bool {
    source_head(surface).is_some()
        || matches!(surface, "divTrunc" | "remTrunc" | "divFloor" | "modFloor")
}

pub(super) fn captured(symbol: &str, kind: u64) -> Result<Option<&'static str>, String> {
    let by_symbol = RANKS.iter().position(|rank| rank.native == symbol);
    let by_kind = RANKS.iter().position(|rank| rank.kind == kind);
    if by_symbol != by_kind {
        return Err(format!(
            "invalid integer division snapshot kind {kind} for '{symbol}'"
        ));
    }
    Ok(by_symbol.map(|i| RANKS[i].internal))
}

pub(super) fn solver_alias(surface: &str) -> Option<&'static str> {
    match surface {
        "div" => Some("$caffeine.user.div"),
        "mod" => Some("$caffeine.user.mod"),
        _ => None,
    }
}

pub(super) fn surface_alias(raw: &str) -> Option<&'static str> {
    match raw {
        "$caffeine.user.div" => Some("div"),
        "$caffeine.user.mod" => Some("mod"),
        _ => None,
    }
}
