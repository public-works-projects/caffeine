//! Integer division conventions from [Boute1992], §§2.1, 2.3 and 2.4.
//! Only Euclid is primitive in [SMTLIBInts27], Ints 2.7, div/mod.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Convention {
    Euclid,
    Trunc,
    Floor,
}

impl Convention {
    pub fn quotient(self) -> &'static str {
        match self {
            Self::Euclid => "$int.div",
            Self::Trunc => "$int.divTrunc",
            Self::Floor => "$int.divFloor",
        }
    }

    pub fn remainder(self) -> &'static str {
        match self {
            Self::Euclid => "$int.mod",
            Self::Trunc => "$int.remTrunc",
            Self::Floor => "$int.modFloor",
        }
    }
}

const CALLS: [(Convention, &str, &str); 3] = [
    (Convention::Euclid, "divEuclid", "remEuclid"),
    (Convention::Trunc, "divTrunc", "remTrunc"),
    (Convention::Floor, "divFloor", "modFloor"),
];

pub fn rank(surface: &str) -> Option<&'static str> {
    CALLS.iter().find_map(|&(law, q, r)| {
        if surface == q {
            Some(law.quotient())
        } else if surface == r {
            Some(law.remainder())
        } else {
            None
        }
    })
}

pub fn name(rank: &str) -> Option<&'static str> {
    CALLS.iter().find_map(|&(law, q, r)| {
        if rank == law.quotient() {
            Some(q)
        } else if rank == law.remainder() {
            Some(r)
        } else {
            None
        }
    })
}

pub fn reserved(surface: &str) -> bool {
    rank(surface).is_some()
}
