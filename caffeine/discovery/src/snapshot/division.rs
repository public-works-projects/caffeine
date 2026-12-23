//! [SMTLIBInts27] Ints 2.7, :funs and :definition. Preserve the native
//! Euclidean ranks independently of any same-spelled source functions.

const RANKS: [(&str, &str, u64); 2] = [
    ("div", "$int.div", 523), // Z3_OP_IDIV
    ("mod", "$int.mod", 525), // Z3_OP_MOD
];

pub(super) fn head(operator: &str) -> Option<&'static str> {
    RANKS
        .iter()
        .find(|rank| rank.0 == operator)
        .map(|rank| rank.1)
}

pub(super) fn operator(head: &str) -> Option<&'static str> {
    RANKS.iter().find(|rank| rank.1 == head).map(|rank| rank.0)
}

pub(super) fn captured(symbol: &str, kind: u64) -> Result<Option<&'static str>, String> {
    let by_symbol = RANKS.iter().position(|rank| rank.0 == symbol);
    let by_kind = RANKS.iter().position(|rank| rank.2 == kind);
    if by_symbol != by_kind {
        return Err(format!(
            "invalid integer division snapshot kind {kind} for '{symbol}'"
        ));
    }
    Ok(by_symbol.map(|i| RANKS[i].1))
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
