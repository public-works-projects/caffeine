//! R-STEPS-01. What each spec rests on. A spec stands by a postulate until
//! one of its proofs is checked, and by its proofs from then on. A proof of
//! `t` may cite only what stands without `t`, so no two proofs lean on
//! each other. Specs that are proved together stand together.
//! Local derivation: in a group each member is used only at a smaller
//! measure of one shared shape, so a least failing use cannot exist. Nothing
//! in a group counts until all of it is proved, and each member assumes what
//! any of them does.
use std::collections::{BTreeMap, BTreeSet};

pub(crate) type Names<'a> = BTreeSet<&'a str>;

#[derive(Clone, Default)]
pub(crate) struct Standing<'a> {
    postulated: Names<'a>,
    // Each checked proof, with the specs that it cites.
    proofs: Vec<(&'a str, Names<'a>)>,
    /// Specs that lead back to each other, at least two in each group.
    pub groups: Vec<Names<'a>>,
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

    pub fn group(&self, name: &str) -> Option<&Names<'a>> {
        self.groups.iter().find(|group| group.contains(name))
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
                if Some(*name) == barred || self.group(name).is_some() {
                    continue;
                }
                if let Some(rests) = rests_on(&found, cited)
                    && found.get(name).is_none_or(|old| rests.len() < old.len())
                {
                    found.insert(name, rests);
                    changed = true;
                }
            }
            for group in &self.groups {
                let first = *group.first().expect("two members");
                if barred.is_some_and(|name| group.contains(name)) {
                    continue;
                }
                if let Some(rests) = self.together(group, &found)
                    && found.get(first).is_none_or(|old| rests.len() < old.len())
                {
                    found.extend(group.iter().map(|&name| (name, rests.clone())));
                    changed = true;
                }
            }
            if !changed {
                return found;
            }
        }
    }

    // What a group assumes, once every member has its proof.
    fn together(
        &self,
        group: &Names<'a>,
        found: &BTreeMap<&'a str, Names<'a>>,
    ) -> Option<Names<'a>> {
        let mut cited = Names::new();
        for name in group {
            let (_, own) = self.proofs.iter().find(|proof| proof.0 == *name)?;
            cited.extend(own.difference(group));
        }
        rests_on(found, &cited)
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
