//! Which statements lead to which. The first reading takes from each proof
//! its `decreases` line and the names after `by`. What does not lead back is
//! an ordinary rule, wherever it stands. Statements that lead back to each
//! other are proved together, each at smaller values.
use super::*;
use crate::measure::circle;
use crate::standing::{Names, Standing};
use std::collections::BTreeSet;

// Who cites whom, and where.
type Link<'a> = (&'a str, &'a str, Span);

/// What the first reading finds in the proofs.
#[derive(Default)]
pub struct Links<'a> {
    links: Vec<Link<'a>>,
    // What each leads to by any of its proofs.
    leads: BTreeMap<&'a str, Names<'a>>,
    // How everything will stand once every proof is checked.
    coming: Standing<'a>,
    measures: BTreeMap<&'a str, (Option<Measure>, Span)>,
    // Members of a group with more than one proof.
    twice: Names<'a>,
    // Those whose `decreases` line is wrong.
    unread: Names<'a>,
}

/// What one proof may use.
pub struct Uses<'a> {
    /// Each statement that it cites, with a message if it may not be used.
    pub cited: BTreeMap<&'a str, Option<String>>,
    pub group: BTreeMap<&'a str, Measure>,
    /// For a member of the group, the way there and back.
    pub ways: BTreeMap<&'a str, String>,
}

// The statements that can be reached from each, and how many were copied
// to find them.
fn reached<'a>(links: &[Link<'a>], work: &mut usize) -> BTreeMap<&'a str, Names<'a>> {
    let mut leads = BTreeMap::<_, Names>::new();
    for (user, used, _) in links {
        leads.entry(*user).or_default().insert(*used);
    }
    let names: Vec<_> = leads.keys().copied().collect();
    for middle in &names {
        let further = leads[middle].clone();
        for own in leads.values_mut().filter(|own| own.contains(middle)) {
            own.extend(&further);
            *work += further.len();
        }
    }
    leads
}

impl Links<'_> {
    /// The work of asking once what will stand without some statement.
    pub fn work(&self) -> usize {
        self.coming.work()
    }
}

// A slip in the word `decreases`.
fn near(word: &str) -> bool {
    word != "decreases"
        && ["decreas", "decrese"]
            .iter()
            .any(|start| word.starts_with(start))
}

impl<'a> Program<'a> {
    /// Read the first line of each proof and what it cites. A mistake there
    /// is found again when that proof is judged.
    pub(super) fn link(
        &mut self,
        p: &mut Reader<'a>,
        proofs: &[usize],
        seen: Seen<'_, 'a>,
    ) -> Result<()> {
        let end = p.place();
        let mut found = Links {
            coming: self.book.standing.clone(),
            ..Links::default()
        };
        for &place in proofs {
            if self.needless(p.proof_at(place)) {
                continue;
            }
            if let Err(error) = self.head(p, place, &mut found)
                && self.lacks(p, &error).is_none()
            {
                self.fault(error, seen);
            }
        }
        p.go(end);
        let mut work = 0;
        found.leads = reached(&found.links, &mut work);
        let users = found.leads.len().saturating_mul(found.coming.work());
        self.charge(work.saturating_add(users), p.through(0))?;
        // One that stands without the user does not lead back to it.
        let mut without = BTreeMap::new();
        for (user, ..) in &found.links {
            without
                .entry(*user)
                .or_insert_with(|| found.coming.without(Some(user)));
        }
        found
            .links
            .retain(|(user, used, _)| !without[user].contains(used));
        let mut work = 0;
        let leads = reached(&found.links, &mut work);
        self.charge(work, p.through(0))?;
        let mut placed = BTreeSet::new();
        for (&name, own) in &leads {
            let mut group: Names = own.iter().copied().collect();
            group.retain(|other| leads.get(other).is_some_and(|back| back.contains(name)));
            if self.book.defines() && group.len() > 1 && placed.insert(name) {
                placed.extend(&group);
                if !found.coming.groups.contains(&group) {
                    found.coming.groups.push(group);
                }
            }
        }
        self.book.standing.groups.clone_from(&found.coming.groups);
        self.links = Some(found);
        Ok(())
    }

    fn head(&self, p: &mut Reader<'a>, place: usize, found: &mut Links<'a>) -> Result<()> {
        let start = p.go(place);
        p.expect("proof")?;
        let name = p.proof_at(place);
        let of = self.proof_of(p).inspect_err(|_| {
            if self.book.specs.contains_key(name) {
                // As below: it is there, and wrong.
                found.coming.prove(name, Names::new());
                found.unread.insert(name);
            }
        });
        let (name, of) = of?;
        let head = p.through(start);
        if !of {
            self.declared(name, &head, p)?;
        }
        let open = p.expect("{");
        let mut cited = Names::new();
        if open.is_ok() {
            for (used, span) in p.cited() {
                for used in self.book.cites(used) {
                    found.links.push((name, used, span.clone()));
                    cited.insert(used);
                }
            }
        }
        cited.remove(name);
        // Whoever cites it waits for it, even if it is wrong.
        found.coming.prove(name, cited);
        let measure = open.and_then(|()| self.measure(p, name));
        let (measure, wrong) = match measure {
            Ok(measure) => (measure, Ok(())),
            Err(error) => (None, Err(error)),
        };
        if wrong.is_err() {
            found.unread.insert(name);
        }
        if found.measures.insert(name, (measure, head)).is_some() {
            found.twice.insert(name);
        }
        wrong
    }

    /// `decreases ..`, if the proof starts with it.
    pub(super) fn measure(&self, p: &mut Reader<'a>, name: &str) -> Result<Option<Measure>> {
        let known = p.heads.contains_key(p.current());
        if self.book.defines() && !known && near(p.current()) {
            return fail("invalid", p.here(), crate::measure::HOW);
        }
        if !self.book.defines() || !p.decreases() {
            return Ok(None);
        }
        let (params, forms) = (&self.book.specs[name].params, &self.book.signature.forms);
        Measure::read(p, params, &|sort| forms.is_kind(sort)).map(Some)
    }

    /// What this proof may cite, and with what it is proved together.
    pub(super) fn uses(
        &self,
        p: &Reader<'a>,
        name: &'a str,
        cited: Names<'a>,
        own: Option<&Measure>,
    ) -> Result<Uses<'a>> {
        let links = self.links.as_ref().expect("a first reading");
        let coming = &links.coming;
        let mut uses = Uses {
            cited: BTreeMap::new(),
            group: own.iter().map(|own| (name, (*own).clone())).collect(),
            ways: BTreeMap::new(),
        };
        let group = coming.group(name);
        for &member in group.into_iter().flatten().filter(|&&other| other != name) {
            if cited.contains(member) {
                let there = circle(&links.links, name, member, |at| p.line_of(at));
                uses.ways.insert(member, there);
            }
        }
        if let Some(group) = group {
            self.together(p, name, group)?;
            for member in group {
                if let Some(measure) = &links.measures[member].0 {
                    uses.group.insert(member, measure.clone());
                }
            }
        }
        let without = coming.without(Some(name));
        for used in cited {
            let back = || links.leads.get(used).is_some_and(|own| own.contains(name));
            let refusal = if used == name && !self.book.defines() {
                Some(format!("`{name}` cannot be used in a proof of `{name}`"))
            } else if used == name
                || without.contains(used)
                || group.is_some_and(|group| group.contains(used))
            {
                None
            } else if self.unread.is_some() {
                // What it lacks may stand where nothing was read.
                None
            } else if !(coming.proved(used) || coming.postulated(used)) {
                Some(format!("`{name}` cites `{used}`, which has no proof"))
            } else if back() {
                Some(format!(
                    "`{used}` rests on `{name}`. `{name}` cannot be used in a proof of `{name}`"
                ))
            } else {
                // Something that it rests on has no proof, and says so there.
                None
            };
            uses.cited.insert(used, refusal);
        }
        Ok(uses)
    }

    // Whether the members of a group can be compared with each other.
    fn together(&self, p: &Reader<'a>, name: &str, group: &Names<'a>) -> Result<()> {
        let links = self.links.as_ref().expect("a first reading");
        // Another proof of the same statement may be the one that cites.
        let mut own = links.links.iter().filter(|link| link.0 == name);
        let link = own.find(|link| link.1 != name && group.contains(link.1));
        let other = link.expect("a member leads to another").1;
        let way = circle(&links.links, name, other, |at| p.line_of(at));
        let head = links.measures[name].1.clone();
        let circle = format!("`{name}` and `{other}` use each other: {way}");
        if let Some(two) = group.iter().find(|member| links.twice.contains(*member)) {
            let message = format!("{circle}. `{two}` has two proofs. Only one can take part");
            return fail("invalid", head, message);
        }
        let lacking = group
            .iter()
            .find(|&&member| links.measures[member].0.is_none());
        if let Some(lacking) = lacking {
            let why = match links.unread.contains(lacking) {
                true => format!("The first line of the proof of `{lacking}` is wrong"),
                false => format!("The proof of `{lacking}` has none"),
            };
            let message = format!("{circle}. Each needs `decreases`. {why}");
            return fail("invalid", head, message);
        }
        let own = links.measures[name].0.as_ref().expect("a measure");
        let shape = |member: &&&str| {
            let other = links.measures[**member].0.as_ref();
            !own.same_shape(other.expect("a measure"))
        };
        if let Some(odd) = group.iter().find(shape) {
            let message = format!(
                "`{name}` and `{odd}` use each other, so what `decreases` lists must have the \
                 same shape in each: the same number of levels, of the same kinds"
            );
            return fail("invalid", head, message);
        }
        Ok(())
    }
}
