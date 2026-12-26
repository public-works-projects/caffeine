//! What gets smaller. `decreases a, max(b, c), multiset(d, e) rank 1` lists
//! levels that are compared in order. Every value of a data type is built in
//! finitely many steps, so its size is a number, and a part has less of it.
//! The comparisons and their order are those of the old checker (tag `old-checker`).
//! [CodishEtAl2010] Def. 7: when a max, a min or a multiset gets smaller.
//! Adapted: no tags and no dual multiset; only equal values are cancelled.
//! Levels in order: compare [BulwahnKraussNipkow2007] §3.3. Here each
//! comparison also names the pairs that it rests on, since a proof must show
//! why they hold.
//! A whole number, like `n` or `10 - n`, falls from a known floor on. Compare
//! the old checker, TERM-NUM; there a line named the floor and the fall. A
//! number and a data type are never compared.
use caffeine_language::check::Signature;
use caffeine_language::read::Reader;
use caffeine_language::syntax::{Parameter, Term};
use caffeine_language::types::{Symbol, Type};
use caffeine_language::{Result, Span, fail};
pub use falls::Falls;
use std::collections::{BTreeMap, BTreeSet};

mod falls;

pub const HOW: &str = "Write `decreases a` with the input that gets smaller, or \
    `decreases a, b` to compare b where a stays the same. `max(a, b)`, `min(a, b)` and \
    `multiset(a, b)` compare inputs together, and `rank` with a number can stand last";

#[derive(Clone, Copy, Eq, PartialEq)]
enum Kind {
    One,
    Max,
    Min,
    Multiset,
}

const KINDS: [(&str, Kind); 3] = [
    ("max", Kind::Max),
    ("min", Kind::Min),
    ("multiset", Kind::Multiset),
];

#[derive(Clone)]
struct Level {
    kind: Kind,
    // The places of its inputs. After them come the terms of the measure.
    inputs: Vec<usize>,
}

#[derive(Clone)]
pub struct Measure<'a> {
    levels: Vec<Level>,
    inputs: usize,
    /// Whole numbers.
    pub terms: Vec<Term<'a>>,
    rank: u64,
}

use Relation::{Same, Smaller, Unknown};
pub use caffeine_propagator::Relation;

/// One row for each input of the use, one column for each input given.
pub type Table = [Vec<Relation>];
/// The places in the table that an answer rests on.
type Used = Vec<(usize, usize)>;

impl<'a> Measure<'a> {
    pub fn one(input: usize) -> Self {
        Self {
            inputs: usize::MAX,
            terms: vec![],
            levels: vec![Level {
                kind: Kind::One,
                inputs: vec![input],
            }],
            rank: 0,
        }
    }

    pub fn multiset(inputs: Vec<usize>) -> Self {
        Self {
            inputs: usize::MAX,
            terms: vec![],
            levels: vec![Level {
                kind: Kind::Multiset,
                inputs,
            }],
            rank: 0,
        }
    }

    /// The same with other names for the inputs.
    pub fn with(
        &self,
        params: &[Parameter<'a>],
        values: Vec<Term<'a>>,
        span: &Span,
    ) -> Result<Self> {
        let call = Term::call(Symbol::sign(""), values);
        Ok(Self {
            terms: put_in(&self.terms, params, &call, span)?,
            ..self.clone()
        })
    }

    /// The words after `decreases`.
    pub fn read(
        p: &mut Reader<'a>,
        params: &[Parameter<'a>],
        signature: &Signature<'a>,
    ) -> Result<Self> {
        let mut levels = vec![];
        let mut terms = vec![];
        loop {
            let kind = KINDS.iter().find(|kind| kind.0 == p.current());
            let kind = kind.filter(|_| p.next() == "(");
            let mut one = |p: &mut Reader<'a>| Self::input(p, params, signature, &mut terms);
            levels.push(match kind {
                Some(&(word, kind)) => {
                    let start = p.here().start;
                    p.expect(word)?;
                    let inputs = p.list(one)?;
                    if inputs.is_empty() {
                        return fail("invalid", p.through(start), "Name an input");
                    }
                    Level { kind, inputs }
                }
                None => Level {
                    kind: Kind::One,
                    inputs: vec![one(p)?],
                },
            });
            if !p.eat(",") {
                break;
            }
        }
        let mut rank = 0;
        if p.eat("rank") {
            let Some(number) = p.number() else {
                return fail("invalid", p.here(), "Expected a number after `rank`");
            };
            rank = number;
        }
        let more = params.iter().any(|param| param.name == p.current());
        if !p.newline() && (more || matches!(p.current(), "(" | "and" | "or")) {
            return fail("invalid", p.here(), HOW);
        }
        Ok(Self {
            levels,
            inputs: params.len(),
            terms,
            rank,
        })
    }

    fn input(
        p: &mut Reader<'a>,
        params: &[Parameter<'a>],
        signature: &Signature<'a>,
        terms: &mut Vec<Term<'a>>,
    ) -> Result<usize> {
        let span = p.here();
        if p.whole && starts_number(p, params) {
            let term = match p.value() {
                Ok(term) => term,
                // A limit is no slip in the words.
                Err(error) if error.status == "unsupported" => return Err(error),
                Err(_) => return fail("invalid", span, HOW),
            };
            let span = p.through(span.start);
            // An input with forms stands without parentheses.
            let form = signature.sort_of(&term, params, &span);
            let sort = form.ok().and_then(|found| found.1);
            if sort.is_some_and(|sort| signature.forms.is_kind(&sort)) {
                return fail("invalid", span, HOW);
            }
            terms.push(signature.check(&term, params, Some(&Type::whole()), &span)?);
            return Ok(params.len() + terms.len() - 1);
        }
        let Ok(name) = p.name() else {
            return fail("invalid", span, HOW);
        };
        let Some(at) = params.iter().position(|param| param.name == name) else {
            let message = format!("`decreases` names `{name}`, which is not an input");
            return fail("invalid", span, message);
        };
        if !signature.forms.is_kind(&params[at].sort) {
            let message = format!("`{name}` has no forms, so nothing is known about its size");
            return fail("invalid", span, message);
        }
        Ok(at)
    }

    /// Why a comparison failed that rests on a whole number: where it stands
    /// in the table, new and old. The first level that is not the same decides.
    pub fn failed(&self, used: &Self, table: &Table) -> Option<(usize, usize)> {
        for (before, after) in self.levels.iter().zip(&used.levels) {
            let (new, old) = (after.inputs[0], before.inputs[0]);
            match compare(before, after, table).0 {
                Same => (),
                _ if before.kind != Kind::One => return None,
                _ if new < used.inputs || old < self.inputs => return None,
                _ => return Some((new - used.inputs, old - self.inputs)),
            }
        }
        None
    }

    /// Those that use each other compare their levels one by one.
    pub fn same_shape(&self, other: &Self) -> bool {
        let kinds = |measure: &Self| -> Vec<_> { measure.levels.iter().map(|l| l.kind).collect() };
        kinds(self) == kinds(other)
    }

    /// Whether a use gets smaller, by the pairs that say so. `self` belongs
    /// to the user, and `used` to what it uses.
    pub fn decreases(&self, used: &Self, table: &Table) -> Option<Used> {
        if !self.same_shape(used) {
            return None;
        }
        let mut because = vec![];
        for (before, after) in self.levels.iter().zip(&used.levels) {
            let (relation, pairs) = compare(before, after, table);
            because.extend(pairs);
            match relation {
                Smaller => return Some(because),
                Unknown => return None,
                Same => (),
            }
        }
        (used.rank < self.rank).then_some(because)
    }
}

// Whether a number begins here, and not an input that has forms.
fn starts_number(p: &Reader, params: &[Parameter]) -> bool {
    match params.iter().find(|param| param.name == p.current()) {
        Some(param) => param.sort.is_whole(),
        None => {
            let first = p.current().chars().next();
            first.is_some_and(|c| c.is_ascii_digit() || matches!(c, '-' | '('))
                || p.heads.contains_key(p.current()) && p.next() == "("
        }
    }
}

// For a whole level, Same says no more than "not larger".
fn compare(before: &Level, after: &Level, table: &Table) -> (Relation, Used) {
    let (old, new) = (&before.inputs, &after.inputs);
    match before.kind {
        Kind::One => (table[new[0]][old[0]], vec![(new[0], old[0])]),
        Kind::Max => cover(new, old, |j, i| (j, i), table),
        Kind::Min => cover(old, new, |i, j| (j, i), table),
        Kind::Multiset => multiset(old, new, table),
    }
}

fn cover(
    targets: &[usize],
    sources: &[usize],
    pair: impl Fn(usize, usize) -> (usize, usize),
    table: &Table,
) -> (Relation, Used) {
    let (mut outcome, mut used) = (Smaller, vec![]);
    for &target in targets {
        let find = |wanted: Relation| {
            let mut pairs = sources.iter().map(|&source| pair(target, source));
            pairs.find(|&(j, i)| table[j][i] == wanted)
        };
        if let Some(below) = find(Smaller) {
            used.push(below);
        } else if let Some(same) = find(Same) {
            used.push(same);
            outcome = Same;
        } else {
            return (Unknown, vec![]);
        }
    }
    (outcome, used)
}

// Take away equal values one for one. Each value left of the new ones must
// be below one left of the old.
fn multiset(old: &[usize], new: &[usize], table: &Table) -> (Relation, Used) {
    let (mut removed, mut added, mut used) = (old.to_vec(), vec![], vec![]);
    for &j in new {
        if let Some(at) = removed.iter().position(|&i| table[j][i] == Same) {
            used.push((j, removed.swap_remove(at)));
        } else {
            added.push(j);
        }
    }
    for &j in &added {
        let Some(&i) = removed.iter().find(|&&i| table[j][i] == Smaller) else {
            return (Unknown, vec![]);
        };
        used.push((j, i));
    }
    let outcome = if removed.is_empty() { Same } else { Smaller };
    (outcome, used)
}

/// The words of a failed comparison, up to its hint.
pub fn unshown(call: &str) -> String {
    format!(
        "`{call}` needs something smaller than what it was given, and the forms do not show that"
    )
}

/// Another measure that would allow a use of the same thing.
pub fn hint(params: &[Parameter], sized: &[usize], table: &Table) -> String {
    let all = Measure::multiset(sized.to_vec());
    if sized.len() < 2 || all.decreases(&all, table).is_none() {
        return String::new();
    }
    let names: Vec<_> = sized.iter().map(|&at| params[at].name).collect();
    let names = names.join(", ");
    format!(". `decreases multiset({names})` would allow this use")
}

// A longer circle is shown by its first steps and its last. Each proof in
// it has the whole of it in its message.
const SHOWN: usize = 8;

/// The lines of a circle: who uses whom, and where.
pub fn circle(
    links: &[(&str, &str, Span)],
    from: &str,
    to: &str,
    line: impl Fn(usize) -> usize,
) -> String {
    let mut uses = BTreeMap::<&str, Vec<usize>>::new();
    for (id, link) in links.iter().enumerate() {
        uses.entry(link.0).or_default().push(id);
    }
    let mut seen = BTreeSet::new();
    let mut steps: Vec<(usize, Option<usize>)> = vec![];
    let mut at = None;
    loop {
        let here = at.map_or(to, |at: usize| links[steps[at].0].1);
        if at.is_some() && here == from {
            break;
        }
        for &id in uses.get(here).into_iter().flatten() {
            if seen.insert(links[id].1) {
                steps.push((id, at));
            }
        }
        let next = at.map_or(0, |at| at + 1);
        if next >= steps.len() {
            return String::new();
        }
        at = Some(next);
    }
    let mut way = vec![];
    while let Some(step) = at {
        way.push(steps[step].0);
        at = steps[step].1;
    }
    way.extend(links.iter().position(|link| (link.0, link.1) == (from, to)));
    way.reverse();
    let say = |&id: &usize| {
        let (user, used, span) = &links[id];
        format!("{user} uses {used} (line {})", line(span.start))
    };
    let mut said: Vec<_> = way.iter().take(SHOWN).map(say).collect();
    if way.len() > SHOWN {
        said.truncate(SHOWN / 2);
        said.push(format!("{} more", way.len() - SHOWN / 2 - 1));
        said.extend(way.last().map(say));
    }
    said.join(", ")
}

/// The numbers of a measure at a use of it.
pub fn put_in<'a>(
    terms: &[Term<'a>],
    params: &[Parameter<'a>],
    call: &Term<'a>,
    span: &Span,
) -> Result<Vec<Term<'a>>> {
    let names = params.iter().map(|param| param.name);
    let values = names.zip(call.args.iter().flatten()).collect();
    let mut fuel = 65_536;
    let terms = terms.iter();
    terms
        .map(|term| term.instantiate(&values, &mut fuel, span))
        .collect()
}
