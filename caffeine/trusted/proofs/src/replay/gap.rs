//! [DavisEtAl1962] one-literal clause rule and splitting rule. Look for a
//! situation that the rows allow and no case covers, then keep only what
//! matters in it. Adapted: rows are formulas, not clauses, so a letter is
//! forced when its other value makes a row false. For messages alone.
use super::*;
use caffeine_language::key::Key;
use caffeine_propagator::Core;

pub(super) enum Gap<'a> {
    Found(Vec<Formula<'a>>),
    /// Every situation is covered. These are the letters of the rows.
    Nothing(Vec<Formula<'a>>),
    Unknown,
}

type Situation = Vec<Option<bool>>;

// A row or the denial of a case, over numbered letters.
enum Node {
    All(Vec<Self>),
    Any(Vec<Self>),
    Letter(bool, usize),
    Same(bool, Box<[Self; 2]>),
}

pub(super) struct Search<'w, 'a> {
    forms: Rc<Forms<'a>>,
    letters: Vec<Atom<'a>>,
    // Each with the letters in it.
    wanted: Vec<(Node, Vec<usize>)>,
    // Where the denied cases begin among them.
    denied: usize,
    work: &'w mut usize,
    // What has to be left of it.
    floor: usize,
}

// The most work for one search.
const WORK: usize = 1_048_576;

struct Tired;

impl<'w, 'a> Search<'w, 'a> {
    pub fn new(
        forms: &Rc<Forms<'a>>,
        rows: &[&Formula<'a>],
        cases: &Formula<'a>,
        work: &'w mut usize,
    ) -> Self {
        let mut search = Self {
            forms: Rc::clone(forms),
            letters: vec![],
            wanted: vec![],
            denied: 0,
            floor: work.saturating_sub(WORK),
            work,
        };
        let keys = rows.iter().map(|row| Key::of(row).same());
        let denied = std::iter::once_with(|| Key::of(cases).same().negated());
        for key in keys.chain(denied) {
            search.denied = search.wanted.len();
            if *search.work <= search.floor {
                break;
            }
            for part in key.conjuncts() {
                let mut used = vec![];
                let node = search.node(part, &mut used);
                search.wanted.push((node, used));
            }
        }
        search
    }

    fn node(&mut self, key: &Key<'a>, used: &mut Vec<usize>) -> Node {
        match key {
            Key::And(parts) => Node::All(parts.iter().map(|k| self.node(k, used)).collect()),
            Key::Or(parts) => Node::Any(parts.iter().map(|k| self.node(k, used)).collect()),
            Key::Iff(sign, left, right) => {
                let sides = [self.node(left, used), self.node(right, used)];
                Node::Same(*sign, Box::new(sides))
            }
            Key::Atom(sign, atom) => {
                let known = self.letters.iter().position(|old| old == atom);
                let id = known.unwrap_or(self.letters.len());
                *self.work = self.work.saturating_sub(4 + id);
                if known.is_none() {
                    self.letters.push(atom.clone());
                }
                if !used.contains(&id) {
                    used.push(id);
                }
                Node::Letter(*sign, id)
            }
        }
    }

    pub fn run(mut self) -> Gap<'a> {
        if *self.work <= self.floor {
            return Gap::Unknown;
        }
        let start = vec![None; self.letters.len()];
        let found = match self.fill(start) {
            Err(Tired) => return Gap::Unknown,
            Ok(None) => {
                let letters = self.letters.into_iter();
                return Gap::Nothing(letters.map(Formula::Atomic).collect());
            }
            Ok(Some(found)) => found,
        };
        let kept = self.shorten(found);
        let mut gap = vec![];
        for sign in [true, false] {
            let ids = (0..kept.len()).filter(|&id| kept[id] == Some(sign));
            gap.extend(ids.map(|id| self.literal(id, sign)));
        }
        Gap::Found(gap)
    }

    fn literal(&self, id: usize, sign: bool) -> Formula<'a> {
        let letter = Formula::Atomic(self.letters[id].clone());
        match sign {
            true => letter,
            false => Formula::Not(Box::new(letter)),
        }
    }

    // Follow what must be, then try the first open letter both ways.
    fn fill(&mut self, mut now: Situation) -> std::result::Result<Option<Situation>, Tired> {
        let mut moved = true;
        while std::mem::take(&mut moved) {
            for (node, used) in &self.wanted {
                let cost = 1 + used.len() * used.len();
                *self.work = self.work.saturating_sub(cost);
                if *self.work <= self.floor {
                    return Err(Tired);
                }
                match node.value(&now) {
                    Some(true) => continue,
                    Some(false) => return Ok(None),
                    None => (),
                }
                for &id in used {
                    for sign in [true, false] {
                        if now[id].is_none() {
                            now[id] = Some(sign);
                            let clash = node.value(&now) == Some(false);
                            now[id] = clash.then_some(!sign);
                            moved |= clash;
                        }
                    }
                }
            }
        }
        if self.wanted.iter().all(|(w, _)| w.value(&now) == Some(true)) {
            *self.work = self.work.saturating_sub(4096);
            if self.possible(&now)? {
                return Ok(Some(now));
            }
        }
        let Some(open) = now.iter().position(Option::is_none) else {
            return Ok(None);
        };
        for sign in [false, true] {
            let mut next = now.clone();
            next[open] = Some(sign);
            if let Some(found) = self.fill(next)? {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }

    // The letters know nothing of equality.
    fn possible(&mut self, now: &Situation) -> std::result::Result<bool, Tired> {
        if !self
            .letters
            .iter()
            .any(|l| matches!(l, Atom::Equal(..) | Atom::Is(..)))
        {
            return Ok(true);
        }
        let known = now.iter().enumerate();
        let known = known.filter_map(|(id, value)| Some(self.literal(id, (*value)?)));
        let known: Vec<_> = known.collect();
        let known: Vec<_> = known.iter().collect();
        let clash = Core::follows(&self.forms, &known, &Formula::False, self.work);
        clash.map(|clash| !clash).map_err(|_| Tired)
    }

    // Name only what rules the cases out. Leave out each letter that is not
    // needed for that, first those that hold.
    // [BelovEtAl2012] §2, Algorithm 1, on the letters of one situation instead
    // of clauses: forget a letter, and keep it only if some case would no
    // longer be ruled out.
    fn shorten(&self, mut found: Situation) -> Situation {
        for sign in [true, false] {
            for id in 0..found.len() {
                if found[id] == Some(sign) {
                    found[id] = None;
                    let enough = |w: &(Node, _)| w.0.value(&found) == Some(true);
                    if !self.wanted[self.denied..].iter().all(enough) {
                        found[id] = Some(sign);
                    }
                }
            }
        }
        found
    }
}

impl Node {
    fn value(&self, now: &Situation) -> Option<bool> {
        // One part can settle a group. Otherwise every part must be known.
        let group = |parts: &[Self], settles: bool| {
            let mut known = true;
            for part in parts {
                match part.value(now) {
                    Some(value) if value == settles => return Some(settles),
                    value => known &= value.is_some(),
                }
            }
            known.then_some(!settles)
        };
        match self {
            Self::All(parts) => group(parts, false),
            Self::Any(parts) => group(parts, true),
            Self::Letter(sign, id) => now[*id].map(|value| value == *sign),
            Self::Same(sign, sides) => {
                let [left, right] = sides.each_ref().map(|side| side.value(now));
                Some((left? == right?) == *sign)
            }
        }
    }
}
