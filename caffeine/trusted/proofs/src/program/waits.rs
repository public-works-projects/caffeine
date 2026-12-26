//! What a proof whose lines all hold still needs. It never counts as checked
//! before that is there.
use super::*;
use crate::standing::{Names, Standing};

pub struct Waits<'p, 'a> {
    all: &'p Standing<'a>,
    by_definition: &'p BTreeMap<&'a str, Names<'a>>,
    /// Every spec that stands, and what it assumes.
    pub standing: BTreeMap<&'a str, Names<'a>>,
    // The proofs of each spec whose lines all hold.
    proofs: BTreeMap<&'a str, Vec<&'p Proof<'a>>>,
    // What stands for the proofs of a spec that others lead back to.
    apart: BTreeMap<&'a str, Names<'a>>,
}

impl<'p, 'a> Waits<'p, 'a> {
    pub fn new(program: &'p Program<'a>) -> Self {
        let mut proofs = BTreeMap::<_, Vec<_>>::new();
        for proof in program.proofs.iter().filter(|proof| proof.checked) {
            proofs.entry(proof.name).or_default().push(proof);
        }
        let all = &program.book.standing;
        let standing = all.stands();
        // With one proof each, what leads back does not stand at all.
        let turning = match program.proofs.len() > proofs.len() {
            true => all.turning(),
            false => Names::new(),
        };
        let apart = turning.into_iter().map(|name| {
            let mut stands = all.without(Some(name));
            let group = all.group(name).into_iter().flatten();
            stands.extend(group.filter(|name| standing.contains_key(*name)));
            (name, stands)
        });
        Self {
            all,
            by_definition: &program.book.by_definition,
            proofs,
            apart: apart.collect(),
            standing,
        }
    }

    // Whether a proof of `name` can lean on this spec.
    fn stands_for(&self, name: &str, used: &str) -> bool {
        match self.apart.get(name) {
            Some(stands) => stands.contains(used),
            None => self.standing.contains_key(used),
        }
    }

    // The specs that a proof of this one leans on.
    fn needs<'s>(&'s self, name: &str, proof: &'s Proof<'a>) -> impl Iterator<Item = &'a str> + 's {
        let group = self.all.group(name).into_iter().flatten();
        group.chain(&proof.dependencies).copied()
    }

    // The proofs that a step of a function rests on, if there are any.
    fn behind(&self, name: &str) -> Option<&Names<'a>> {
        let proofs = self.by_definition.get(name);
        proofs.filter(|proofs| !proofs.is_empty())
    }

    // A postulate stands in for a proof, but not inside a group.
    fn open_in_group(&self, name: &str) -> impl Iterator<Item = &'a str> {
        let group = self.all.group(name).into_iter().flatten().copied();
        group.filter(|name| !self.all.proved(name))
    }

    /// What this proof uses, or is proved together with, and does not stand.
    /// That another proof of the same statement is finished does not finish
    /// this one.
    pub fn directly(&self, proof: &Proof<'a>) -> Vec<&'a str> {
        if !proof.checked {
            return vec![];
        }
        let needs = self.needs(proof.name, proof);
        let open = |name: &&str| *name != proof.name && !self.stands_for(proof.name, name);
        let mut open: Names = needs
            .filter(open)
            .flat_map(|name| match self.behind(name) {
                Some(proofs) => proofs.iter().copied().filter(open).collect(),
                None => vec![name],
            })
            .chain(self.open_in_group(proof.name))
            .collect();
        // Of a group, name only those whose own lines are still open.
        let done = |name: &&str| self.all.proved(name);
        if !open.iter().all(done) {
            open.retain(|name| !done(name));
        }
        open.into_iter().collect()
    }

    /// The specs without a finished proof that this one rests on, by however
    /// many steps.
    pub fn at_the_root(&self, proof: &Proof<'a>) -> Names<'a> {
        let mut open: Names = self.open_in_group(proof.name).collect();
        let mut seen = Names::from([proof.name]);
        let mut next: Vec<_> = self.needs(proof.name, proof).collect();
        while let Some(name) = next.pop() {
            if self.stands_for(proof.name, name) || !seen.insert(name) {
                continue;
            }
            open.extend(self.open_in_group(name));
            match self.proofs.get(name) {
                Some(own) => next.extend(own.iter().flat_map(|proof| self.needs(name, proof))),
                None => match self.behind(name) {
                    Some(proofs) => next.extend(proofs),
                    None => _ = open.insert(name),
                },
            }
        }
        // Several may wait only for each other.
        if open.is_empty() {
            open.extend(self.directly(proof));
        }
        open
    }
}
