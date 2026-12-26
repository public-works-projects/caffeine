//! R-STEPS-01. What each spec rests on. A spec stands by a postulate until
//! one of its proofs is checked, and by its proofs from then on. A proof of
//! `t` may cite only what stands without `t`, so no two proofs lean on
//! each other. Specs that are proved together stand together.
//! Local derivation: in a group each member is used only at a smaller
//! measure of one shared shape, so a least failing use cannot exist. Nothing
//! in a group counts until all of it is proved, and each member assumes what
//! any of them does.
use std::collections::{BTreeMap, BTreeSet};

pub type Names<'a> = BTreeSet<&'a str>;

#[derive(Clone, Default)]
pub struct Standing<'a> {
    postulated: Names<'a>,
    // Each checked proof, with the specs that it cites.
    proofs: Vec<(&'a str, Names<'a>)>,
    // Where the first proof of each is among them.
    first: BTreeMap<&'a str, usize>,
    // Names and citations in all.
    size: usize,
    /// Specs that lead back to each other, at least two in each group.
    pub groups: Vec<Names<'a>>,
}

// One proof, or one group with all its proofs.
#[derive(Default)]
struct Way<'a> {
    gives: Vec<&'a str>,
    cited: Names<'a>,
}

impl<'a> Standing<'a> {
    pub fn postulate(&mut self, name: &'a str) {
        self.postulated.insert(name);
        self.size += 1;
    }

    /// The work of one `without`. Each name and each citation is looked at
    /// once, and costs as much time as a few units in the judge.
    pub fn work(&self) -> usize {
        self.size.saturating_mul(4)
    }

    pub fn prove(&mut self, name: &'a str, cited: Names<'a>) {
        self.size += 1 + cited.len();
        self.first.entry(name).or_insert(self.proofs.len());
        self.proofs.push((name, cited));
    }

    /// The most work that `stands` can take: two walks, and one for each
    /// further proof of a statement.
    pub fn work_of_all(&self) -> usize {
        let further = self.proofs.len() - self.first.len();
        self.work().saturating_mul(2 + further)
    }

    /// This proof counts no longer.
    pub fn withdraw(&mut self, name: &str, cited: &Names<'a>) {
        let mut proofs = self.proofs.iter();
        if let Some(at) = proofs.position(|proof| proof.0 == name && proof.1 == *cited) {
            self.proofs.remove(at);
            self.first.clear();
            for (at, (name, _)) in self.proofs.iter().enumerate() {
                self.first.entry(name).or_insert(at);
            }
        }
    }

    pub fn postulated(&self, name: &str) -> bool {
        self.postulated.contains(name)
    }

    pub fn proved(&self, name: &str) -> bool {
        self.first.contains_key(name)
    }

    /// The postulates still assumed.
    pub fn assumed(&self) -> impl Iterator<Item = &'a str> {
        let assumed = self.postulated.iter().copied();
        assumed.filter(|name| !self.proved(name))
    }

    /// The specs that lead back to themselves by checked proofs, and those
    /// that lead to one of them.
    pub fn turning(&self) -> Names<'a> {
        let mut waits: BTreeMap<_, usize> = self.first.keys().map(|name| (*name, 0)).collect();
        let mut users = BTreeMap::<_, Vec<_>>::new();
        for (name, cited) in &self.proofs {
            for used in cited.iter().filter(|used| self.proved(used)) {
                *waits.get_mut(name).expect("a proved spec") += 1;
                users.entry(*used).or_default().push(*name);
            }
        }
        let ready = waits.iter().filter(|(_, count)| **count == 0);
        let mut ready: Vec<_> = ready.map(|(name, _)| *name).collect();
        while let Some(done) = ready.pop() {
            waits.remove(done);
            for name in users.remove(done).unwrap_or_default() {
                let count = waits.get_mut(name).expect("it still waits");
                *count -= 1;
                if *count == 0 {
                    ready.push(name);
                }
            }
        }
        waits.into_keys().collect()
    }

    /// Whether some checked proofs lead from one spec to another.
    pub fn leads(&self, from: &str, to: &str) -> bool {
        let mut cites = BTreeMap::<&str, Vec<_>>::new();
        for (name, cited) in &self.proofs {
            cites.entry(name).or_default().push(cited);
        }
        let mut next = vec![from];
        while let Some(name) = next.pop() {
            if name == to {
                return true;
            }
            next.extend(cites.remove(name).into_iter().flatten().flatten());
        }
        false
    }

    pub fn group(&self, name: &str) -> Option<&Names<'a>> {
        self.groups.iter().find(|group| group.contains(name))
    }

    /// Every spec that stands without one of them.
    pub fn without(&self, barred: Option<&str>) -> Names<'a> {
        let assumed = self.assumed().filter(|name| Some(*name) != barred);
        let ways = self.follow(barred, &BTreeSet::new());
        let proved = ways.into_iter().flat_map(|way| way.gives);
        assumed.chain(proved).collect()
    }

    /// Every spec that stands, and what it assumes. One proof of each counts,
    /// for whoever cites it: the first in the file with which all still
    /// stands that can stand.
    pub fn stands(&self) -> BTreeMap<&'a str, Names<'a>> {
        let all = self.follow(None, &BTreeSet::new()).len();
        let mut places = BTreeMap::<_, Vec<usize>>::new();
        for (at, (name, _)) in self.proofs.iter().enumerate() {
            places.entry(name).or_default().push(at);
        }
        let mut left_out = BTreeSet::new();
        for (at, (name, _)) in self.proofs.iter().enumerate() {
            let places = &places[name];
            if places[0] != at || places.len() < 2 {
                continue;
            }
            for &chosen in places {
                let mut without = left_out.clone();
                without.extend(places.iter().filter(|&&at| at != chosen));
                if self.follow(None, &without).len() == all {
                    left_out = without;
                    break;
                }
            }
        }
        let assumed = self.assumed().map(|name| (name, Names::from([name])));
        let mut found: BTreeMap<_, _> = assumed.collect();
        for way in self.follow(None, &left_out) {
            let rests = rests_on(&found, &way.cited).expect("what it cites comes first");
            found.extend(way.gives.into_iter().map(|name| (name, rests.clone())));
        }
        found
    }

    // The proofs and groups that count, except those left out.
    fn ways(&self, barred: Option<&str>, left_out: &BTreeSet<usize>) -> Vec<Way<'a>> {
        let grouped: Names = self.groups.iter().flatten().copied().collect();
        let own = self.proofs.iter().enumerate();
        let own = own.filter(|(at, (name, _))| {
            Some(*name) != barred && !left_out.contains(at) && !grouped.contains(name)
        });
        let own = own.map(|(_, (name, cited))| Way {
            gives: vec![*name],
            cited: cited.clone(),
        });
        let groups = self.groups.iter();
        let groups = groups.filter(|group| barred.is_none_or(|name| !group.contains(name)));
        own.chain(groups.filter_map(|group| self.together(group)))
            .collect()
    }

    // What stands by these proofs, each after all that it cites. Every proof
    // counts what it still waits for, so each citation is looked at once.
    fn follow(&self, barred: Option<&str>, left_out: &BTreeSet<usize>) -> Vec<Way<'a>> {
        let mut ways = self.ways(barred, left_out);
        let mut waits: Vec<_> = ways.iter().map(|way| way.cited.len()).collect();
        let mut users = BTreeMap::<_, Vec<usize>>::new();
        for (at, way) in ways.iter().enumerate() {
            for &name in &way.cited {
                users.entry(name).or_default().push(at);
            }
        }
        let mut ready: Vec<_> = (0..ways.len()).filter(|&at| waits[at] == 0).collect();
        let mut new: Vec<_> = self.assumed().collect();
        new.retain(|name| Some(*name) != barred);
        let (mut found, mut order) = (Names::new(), vec![]);
        loop {
            let used = new.drain(..).filter_map(|name| users.remove(name));
            for at in used.flatten() {
                waits[at] -= 1;
                if waits[at] == 0 {
                    ready.push(at);
                }
            }
            let Some(at) = ready.pop() else {
                return order;
            };
            let way = std::mem::take(&mut ways[at]);
            if found.insert(way.gives[0]) {
                new.extend(&way.gives);
                order.push(way);
            }
        }
    }

    // A group counts once every member has its proof.
    fn together(&self, group: &Names<'a>) -> Option<Way<'a>> {
        let mut cited = Names::new();
        for name in group {
            let (_, own) = &self.proofs[*self.first.get(name)?];
            cited.extend(own.difference(group));
        }
        let gives = group.iter().copied().collect();
        Some(Way { gives, cited })
    }
}

/// What a proof assumes through all that it cites.
pub fn rests_on<'a>(found: &BTreeMap<&'a str, Names<'a>>, cited: &Names<'a>) -> Option<Names<'a>> {
    let mut rests = Names::new();
    for name in cited {
        rests.extend(found.get(name)?);
    }
    Some(rests)
}

#[cfg(test)]
mod tests {
    use super::*;

    const NAMES: [&str; 7] = ["a", "b", "c", "d", "e", "f", "g"];

    // Pass over everything until nothing is new.
    fn slowly<'a>(all: &Standing<'a>, barred: Option<&str>) -> Names<'a> {
        let mut found: Names = all.assumed().filter(|name| Some(*name) != barred).collect();
        loop {
            let before = found.len();
            for (name, cited) in &all.proofs {
                let alone = all.group(name).is_none() && Some(*name) != barred;
                if alone && cited.is_subset(&found) {
                    found.insert(name);
                }
            }
            for group in &all.groups {
                let first = |name: &&&str| all.proofs.iter().find(|proof| proof.0 == **name);
                let good = group.iter().all(|name| {
                    let own = first(&name);
                    own.is_some_and(|own| own.1.difference(group).all(|c| found.contains(c)))
                });
                if good && barred.is_none_or(|name| !group.contains(name)) {
                    found.extend(group);
                }
            }
            if found.len() == before {
                return found;
            }
        }
    }

    #[test]
    fn one_look_at_each_citation_finds_what_many_passes_find() {
        let mut seed = 7_u64;
        let mut next = |n: usize| {
            seed = seed.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(11);
            (seed >> 33) as usize % n
        };
        let mut several = 0;
        for _ in 0..20_000 {
            let mut all = Standing::default();
            if next(3) == 0 {
                let at = next(5);
                all.groups
                    .push(NAMES[at..at + 2 + next(2)].iter().copied().collect());
            }
            for name in NAMES {
                if next(4) == 0 {
                    all.postulate(name);
                }
            }
            for _ in 0..next(12) {
                let cited = (0..next(4)).map(|_| NAMES[next(7)]).collect();
                all.prove(NAMES[next(7)], cited);
            }
            for barred in [None, Some(NAMES[next(7)])] {
                assert_eq!(all.without(barred), slowly(&all, barred));
            }
            let turning = all.turning();
            for (name, cited) in &all.proofs {
                let mut back = cited.iter().map(|used| all.leads(used, name));
                assert!(!back.any(|back| back) || turning.contains(name));
            }
            let stands = all.stands();
            assert!(stands.keys().eq(&all.without(None)));
            several += usize::from(stands.len() > 3);
            // Without all that one assumes, it does not stand.
            for (name, assumed) in &stands {
                let mut fewer = all.clone();
                fewer.postulated.retain(|name| assumed.contains(name));
                assert!(fewer.without(None).contains(name));
            }
        }
        assert!(several > 1000);
    }
}
