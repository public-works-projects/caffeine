//! R-STEPS-01. What each spec rests on. A spec stands by a postulate until
//! one of its proofs is checked, and by its proofs from then on. A proof of
//! `t` may cite only what stands without `t`, so no two proofs lean on
//! each other.
use std::collections::{BTreeMap, BTreeSet};

type Names<'a> = BTreeSet<&'a str>;

#[derive(Default)]
pub(crate) struct Standing<'a> {
    postulated: Names<'a>,
    // Each checked proof, with the specs that it cites.
    proofs: Vec<(&'a str, Names<'a>)>,
}

impl<'a> Standing<'a> {
    pub fn postulate(&mut self, name: &'a str) {
        self.postulated.insert(name);
    }

    pub fn prove(&mut self, name: &'a str, cited: Names<'a>) {
        self.proofs.push((name, cited));
    }

    pub fn postulated(&self, name: &str) -> bool {
        self.postulated.contains(name)
    }

    pub fn proved(&self, name: &str) -> bool {
        self.proofs.iter().any(|proof| proof.0 == name)
    }

    /// The postulates still assumed.
    pub fn assumed(&self) -> impl Iterator<Item = &'a str> {
        let assumed = self.postulated.iter().copied();
        assumed.filter(|name| !self.proved(name))
    }

    /// Every spec that stands without one of them, and what it assumes.
    /// Of several proofs the one with fewest assumptions counts, then the
    /// earliest.
    pub fn without(&self, barred: Option<&str>) -> BTreeMap<&'a str, Names<'a>> {
        let assumed = self.assumed().filter(|name| Some(*name) != barred);
        let mut found: BTreeMap<_, _> = assumed.map(|name| (name, Names::from([name]))).collect();
        loop {
            let mut changed = false;
            for (name, cited) in &self.proofs {
                if Some(*name) == barred {
                    continue;
                }
                if let Some(rests) = rests_on(&found, cited)
                    && found.get(name).is_none_or(|old| rests.len() < old.len())
                {
                    found.insert(name, rests);
                    changed = true;
                }
            }
            if !changed {
                return found;
            }
        }
    }
}

/// What a proof assumes through all that it cites.
pub(crate) fn rests_on<'a>(
    found: &BTreeMap<&'a str, Names<'a>>,
    cited: &Names<'a>,
) -> Option<Names<'a>> {
    let mut rests = Names::new();
    for name in cited {
        rests.extend(found.get(name)?);
    }
    Some(rests)
}
