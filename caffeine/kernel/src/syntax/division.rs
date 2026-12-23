//! Surface names identify the rounding convention. The Core ranks below
//! are the primitive pair of [SMTLIBInts27], Ints 2.7, div/mod.
const EUCLIDEAN: [(&str, &str); 2] = [("divEuclid", "$int.div"), ("remEuclid", "$int.mod")];

pub fn rank(surface: &str) -> Option<&'static str> {
    EUCLIDEAN
        .iter()
        .find(|(s, _)| *s == surface)
        .map(|(_, r)| *r)
}

pub fn name(rank: &str) -> Option<&'static str> {
    EUCLIDEAN.iter().find(|(_, r)| *r == rank).map(|(s, _)| *s)
}

pub fn reserved(surface: &str) -> bool {
    rank(surface).is_some() || matches!(surface, "divTrunc" | "remTrunc" | "divFloor" | "modFloor")
}
