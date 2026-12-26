//! R-STEPS-33. [Gentzen1935I] §II.2.21, or-elimination for a whole block. At
//! its last brace a block asks the judge whether its branches cover
//! everything. If they do, each fact that every branch has becomes a row
//! outside. The judge accepts that row like any other line.
use super::gap::{Gap, Search};
use super::judge::LINE;
use super::*;
use caffeine_language::key::Key;
use caffeine_propagator::{Core, Finish, Lifted, Shared};

/// What a finished block says about lifting, if there is something to say.
pub enum Note {
    /// The branches share something but do not cover everything.
    Missing(String),
    /// It took too much work.
    Unknown(String),
    /// Every branch only repeats what was known before.
    Idle,
}

impl<'a> Proof<'a> {
    /// The block closes. This refuses nothing: what cannot be lifted stays
    /// in the block, and its implications stay with it.
    pub fn finish_block(&mut self, block: usize, span: Span) {
        self.blocks[block].end = Some(span.end);
        self.blocks[block].note = self.lift_shared(block, &span);
    }

    fn lift_shared(&mut self, block: usize, span: &Span) -> Option<Note> {
        let parent = self.blocks[block].parent;
        let question = self.question(block);
        if self.charge(self.facts.len(), span).is_err() {
            return Some(Note::Unknown(tired("what the branches share")));
        }
        let (shared, idle) = self.shared(block);
        let ends = (self.active, parent, block);
        let mut work = LINE.min(self.work);
        let before = work;
        let finish = self.with_core(|proof, core| {
            let usable = &|row, scope| proof.usable(row, scope);
            let cases = proof.blocks[block].cases.as_ref();
            core.finish(ends, (&question, cases), &shared, usable, &mut work)
        });
        self.work = self.work.saturating_sub(before - work);
        let answers = match finish {
            Ok(Finish::Covered(answers)) => answers,
            Ok(Finish::Missing(forms)) => {
                let forms = forms.join("; ");
                return Some(Note::Missing(format!(
                    "Nothing is lifted. Missing: {forms}"
                )));
            }
            // An `if` alone does not claim to cover everything.
            Ok(Finish::Open) if self.blocks[block].partial() => return None,
            Ok(Finish::Open) => return Some(Note::Missing(self.missing(parent, &question))),
            Err(_) => {
                return Some(Note::Unknown(tired(
                    "whether the branches cover everything",
                )));
            }
        };
        if idle && shared.is_empty() {
            return Some(Note::Idle);
        }
        let (mut unshown, mut late) = (vec![], vec![]);
        let mut answers = answers.into_iter();
        for one in shared {
            match answers.next() {
                Some(Some(lifted)) => {
                    let row = self.facts.len();
                    match self.lift_row(&one, &lifted, &question, span) {
                        Ok(()) if self.facts.len() > row => self.blocks[block].lifted.push(row),
                        Ok(()) => (),
                        Err(_) => late.push(one.formula.to_string()),
                    }
                }
                Some(None) => unshown.push(one.formula.to_string()),
                None => late.push(one.formula.to_string()),
            }
        }
        let mut notes = vec![];
        for (why, facts) in [("Could not lift", unshown), ("Too much work to lift", late)] {
            match facts.as_slice() {
                [] => (),
                [one] => notes.push(format!("{why} {one}.")),
                [one, rest @ ..] => notes.push(format!("{why} {one} and {} more.", rest.len())),
            }
        }
        (!notes.is_empty()).then(|| Note::Unknown(notes.join(" ")))
    }

    fn lift_row(
        &mut self,
        one: &Shared<'a>,
        lifted: &Lifted,
        question: &Formula<'a>,
        span: &Span,
    ) -> Result<()> {
        let origin = Origin::Selected {
            reading: "lifted",
            citation: question.to_string(),
            cited: self.witnesses(lifted.place, &lifted.cover.cited),
            partners: self.arms(lifted.place, &lifted.cover),
            approval: lifted.approval,
        };
        self.atomic(span, |proof| {
            proof.record(lifted.place, one.formula.clone(), origin, span)
        })
    }

    // What the branches cover together. For headings this is their `or`. For
    // a `match` the judge asks its forms, value by value.
    fn question(&self, block: usize) -> Formula<'a> {
        let parent = self.blocks[block].parent;
        let paths = self.blocks[block].branches.iter();
        let mut paths = paths.map(|&b| self.outside(parent, &self.path(b)));
        match self.blocks[block].branches.len() {
            1 => paths.next().expect("one branch"),
            _ => Formula::Or(paths.collect()),
        }
    }

    // The rows of a branch itself: what it supposes, what that opens, its
    // lines, and what a block directly in it shows as an implication. What
    // a block further in shows would only repeat the headings between.
    fn own_rows(&self, branch: usize) -> impl Iterator<Item = (usize, &Fact<'a>)> {
        let end = self.scopes[branch].arm.as_ref().and_then(|arm| arm.end);
        let first = self.scopes[branch].assumption.expect("a branch supposes");
        let rows = self.facts.iter().enumerate();
        let rows = rows.take(end.unwrap_or(self.facts.len())).skip(first);
        rows.filter(move |(id, fact)| fact.scope == branch && self.headings(*id) < 2)
    }

    // Each new fact that all branches have, with its row in each of them.
    // The row `false` agrees with everything. Also say whether every branch
    // has lines and all of them say what held before.
    fn shared(&self, block: usize) -> (Vec<Shared<'a>>, bool) {
        let Block {
            parent, branches, ..
        } = &self.blocks[block];
        let rows = self.facts.iter().enumerate();
        let known = rows.filter(|(id, fact)| !fact.conditional() && self.usable(*id, *parent));
        let known: BTreeSet<_> = known.map(|(_, fact)| &fact.same).collect();
        let idle = branches.iter().all(|&branch| {
            let lines = self.own_rows(branch).filter(|(_, fact)| fact.written());
            let mut lines = lines.map(|(_, fact)| known.contains(&fact.same)).peekable();
            lines.peek().is_some() && lines.all(|known| known)
        });
        let falsity = Key::constant(false);
        let rows: Vec<_> = branches
            .iter()
            .map(|&branch| {
                let mut rows = BTreeMap::<_, (bool, usize)>::new();
                for (id, fact) in self.own_rows(branch) {
                    let row = (fact.conditional(), id);
                    let old = rows.entry(&fact.same).or_insert(row);
                    *old = row.min(*old);
                }
                rows
            })
            .collect();
        let mut live = rows.iter().filter(|rows| !rows.contains_key(&falsity));
        let mut wanted: BTreeMap<_, _> = match live.next() {
            Some(rows) => rows.clone(),
            None => rows[0]
                .iter()
                .filter(|r| **r.0 == falsity)
                .map(|r| (*r.0, *r.1))
                .collect(),
        };
        // Prefer a branch that states it to one that shows an implication.
        for rows in live {
            wanted.retain(|key, row| match rows.get(key) {
                Some(other) if row.0 && !other.0 => {
                    *row = *other;
                    true
                }
                other => other.is_some(),
            });
        }
        wanted.retain(|key, _| !known.contains(key));
        let has = |id: usize| {
            let same = &self.facts[id].same;
            wanted.contains_key(same) || known.contains(same)
        };
        let mut news: Vec<_> = wanted.iter().collect();
        news.retain(|(_, (_, id))| !self.behind(*id).any(has));
        news.sort_unstable_by_key(|(_, row)| **row);
        let news = news.into_iter().map(|(key, (_, id))| Shared {
            formula: self.outside(*parent, &self.shown(*id)),
            rows: rows
                .iter()
                .map(|rows| rows.get(&falsity).unwrap_or_else(|| &rows[key]).1)
                .collect(),
        });
        (news.collect(), idle)
    }

    // The rows that already say all of this one: the whole of a part, and
    // what an implication concludes.
    fn behind(&self, id: usize) -> impl Iterator<Item = usize> {
        std::iter::successors(Some(id), |&id| match self.facts[id].origin {
            Origin::Part { source, .. } => Some(source),
            Origin::Conditional { body, .. } => Some(body),
            _ => None,
        })
        .skip(1)
    }

    // `A implies false` is what a block shows. Write `not A`.
    fn shown(&self, id: usize) -> Formula<'a> {
        match &self.facts[id].formula {
            Formula::Implies(head, tail)
                if **tail == Formula::False && self.facts[id].conditional() =>
            {
                iff::denied(head)
            }
            formula => formula.clone(),
        }
    }

    fn clash(&self, rows: &[&Formula<'a>], work: &mut usize) -> bool {
        matches!(
            Search::new(&self.forms, rows, &Formula::False, work).run(),
            Gap::Nothing(_)
        )
    }

    // Name a situation that no branch covers. The search is for the message
    // only. Nothing is accepted because of it, so its work is counted apart
    // from the work that decides.
    fn missing(&mut self, parent: usize, question: &Formula<'a>) -> String {
        let mut work = self.telling;
        let message = self.situation(parent, question, &mut work);
        self.telling = work;
        message
    }

    fn situation(&self, parent: usize, question: &Formula<'a>, work: &mut usize) -> String {
        let rows = self.facts.iter().enumerate();
        let rows = rows.filter(|(id, _)| self.usable(*id, parent));
        let rows: Vec<_> = rows.map(|(_, fact)| &fact.formula).collect();
        *work = work.saturating_sub(self.facts.len());
        match Search::new(&self.forms, &rows, question, work).run() {
            Gap::Found(gap) => {
                let gap: Vec<_> = gap.iter().map(Formula::to_string).collect();
                format!("Nothing is lifted. Missing: {}", gap.join(", "))
            }
            Gap::Nothing(_) if self.clash(&rows, work) => {
                "Nothing is lifted. What is known here is contradictory.".to_owned()
            }
            // Say what is missing, but advise no line: it could be refused.
            Gap::Nothing(letters) => {
                let cases = asked(&self.forms, &rows, question, letters, work);
                let cases = cases.map_or_else(String::new, |on| format!(" without cases on {on}"));
                format!(
                    "Nothing is lifted. The branches cover everything, but forcing \
                     does not show it{cases}."
                )
            }
            Gap::Unknown => "Nothing is lifted. Forcing does not show that the branches \
                             cover everything."
                .to_owned(),
        }
    }
}

fn tired(what: &str) -> String {
    format!("Nothing is lifted. It took too much work to see {what}.")
}

// A letter of the rows whose two answers each make the branches complete.
fn asked<'a>(
    forms: &Rc<Forms<'a>>,
    rows: &[&Formula<'a>],
    question: &Formula<'a>,
    letters: Vec<Formula<'a>>,
    work: &mut usize,
) -> Option<Formula<'a>> {
    let mut settles = |answer: &Formula<'a>| {
        let premises: Vec<_> = rows.iter().copied().chain([answer]).collect();
        let mut own = LINE.min(*work);
        let before = own;
        let found = Core::follows(forms, &premises, question, &mut own);
        *work -= before - own;
        found.unwrap_or(false)
    };
    let mut letters = letters.into_iter().take(32);
    letters.find(|letter| settles(letter) && settles(&Formula::Not(Box::new(letter.clone()))))
}
