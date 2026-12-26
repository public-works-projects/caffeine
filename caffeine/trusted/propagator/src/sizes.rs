//! Which values are smaller than others, for `decreases`. Only what the rows
//! force counts, and each answer comes with a formula that says why.
//! [Leino2012Induction] K. R. M. Leino, Automating Induction with an SMT
//! Solver (2012), §2.3: a value ranks above each of its parts. Adapted: a
//! part counts as smaller only if every form still possible for the value
//! has that part, since a part of the wrong form could be anything.
//! Local derivation: values are compared by class. A step down goes from a
//! written form to what stands in it, or from v to `p(v)`. The equations and
//! tests on the way are the reason. They alone make the last value smaller,
//! so the answer is true wherever the reason is.
use super::letters::{FALSE, Lit};
use super::state::{NEVER, Slot, State, Why};
use super::sweep::{Question, Trial};
use super::{Core, Exhausted};
use caffeine_closure::Node;
use caffeine_language::forms::Forms;

use caffeine_language::syntax::{Atom, Formula, Term};
use caffeine_language::types::{Symbol, Type};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// How an input of a use compares with what the user was given.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Relation {
    Smaller,
    Same,
    Unknown,
}

pub struct Size<'a> {
    pub relation: Relation,
    /// Equations and tests that together give it.
    pub because: Vec<Formula<'a>>,
}

pub struct Sizes<'q, 'a> {
    pub args: &'q [Term<'a>],
    /// What was given: names of inputs.
    pub given: &'q [Term<'a>],
    pub kind: &'q dyn Fn(&Term<'a>) -> Option<Type<'a>>,
    /// What a line says that uses this. As for the condition of any rule, it
    /// is supposed to be false. That helps to find the reasons, and they
    /// stay the condition of the use, so the judge still asks for them.
    pub claim: Option<&'q Formula<'a>>,
}

// A value on the way down: where it comes from, and why.
struct Step<'a> {
    node: Node,
    before: Option<usize>,
    because: Vec<Formula<'a>>,
}

struct Walk<'q, 'a> {
    core: &'q Core<'a>,
    state: &'q State,
    ask: &'q Sizes<'q, 'a>,
    // The written values of each class.
    members: BTreeMap<usize, Vec<Node>>,
    // The nodes that are a part taken of this one.
    parts: BTreeMap<Node, Vec<Node>>,
}

impl<'a> Core<'a> {
    /// One row for each value of a use, one column for each value given.
    pub fn sizes(
        &mut self,
        place: usize,
        ask: &Sizes<'_, 'a>,
        work: &mut usize,
    ) -> Result<Vec<Vec<Size<'a>>>, Exhausted> {
        self.ask(place, |core| core.sized(place, ask, work))
    }

    /// The same where only these formulas are known.
    pub fn sizes_under(
        forms: &Rc<Forms<'a>>,
        premises: &[&Formula<'a>],
        ask: &Sizes<'_, 'a>,
        work: &mut usize,
    ) -> Result<Vec<Vec<Size<'a>>>, Exhausted> {
        let mut core = Self::supposing(forms, premises, work)?;
        let before = *work;
        core.allowance.0 = before;
        let sizes = core.sizes(0, ask, work);
        *work = work.saturating_sub(before - core.allowance.0);
        sizes
    }

    fn sized(
        &mut self,
        place: usize,
        ask: &Sizes<'_, 'a>,
        work: &mut usize,
    ) -> Result<Vec<Vec<Size<'a>>>, Exhausted> {
        if self.db.forms.is_empty() {
            // Only whole numbers get smaller here, and those are not compared here.
            let cell = |_| Size {
                relation: Relation::Unknown,
                because: vec![],
            };
            let row = |_| ask.given.iter().map(cell).collect();
            return Ok(ask.args.iter().map(row).collect());
        }
        let terms = ask.args.iter().chain(ask.given);
        let nodes: Vec<_> = terms.map(|term| self.db.equality.term(term)).collect();
        let claim = ask.claim.map(|claim| self.db.formula(claim));
        self.match_new();
        self.charge(work)?;
        let mut state = self.visit(place)?;
        let (args, given) = nodes.split_at(ask.args.len());
        if let Some(because) = self.impossible(&mut state, work)? {
            let cell = || Size {
                relation: Relation::Smaller,
                because: because.clone(),
            };
            let row = || given.iter().map(|_| cell()).collect();
            return Ok(args.iter().map(|_| row()).collect());
        }
        if let Some(claim) = claim {
            let level = state.path.len() - 1;
            state.put(!claim, level, Why::Denied, Slot::Given);
            state.run(&mut self.db, None, work)?;
        }
        super::state::spend(work, self.db.equality.nodes().len())?;
        let walk = Walk::new(self, &state, ask);
        let ways: Vec<_> = given.iter().map(|&node| walk.down(node)).collect();
        let walk = &walk;
        let rows = args.iter().map(|&arg| {
            let cells = given.iter().zip(&ways);
            cells.map(move |(&old, way)| walk.compare(arg, old, way))
        });
        Ok(rows.map(Iterator::collect).collect())
    }
}

impl<'a> Core<'a> {
    // Rows that cannot all be true, if there are such: by forcing alone they
    // give `false`, as two forms of one value do, a value that is a part of
    // itself, or one with no form left. Then nothing can happen here, and
    // there is nothing to show. Local derivation: the rows are the reason, so
    // a use rests on a condition that is never true, and says nothing false.
    fn impossible(
        &mut self,
        state: &mut State,
        work: &mut usize,
    ) -> Result<Option<Vec<Formula<'a>>>, Exhausted> {
        if state.clash.is_none() {
            return Ok(None);
        }
        let ask = Question {
            seeds: &[],
            floor: 0,
            mark_denial: false,
            usable: &|_, _| true,
        };
        let proof = Trial::new(state, &ask, work).prove(&mut self.db, FALSE)?;
        if proof.plain == NEVER {
            return Ok(None);
        }
        let rows = proof.plain_evidence.rows;
        let own = self.places.iter().flat_map(|place| &place.own);
        let own = own.map(|&(part, row)| (part, row));
        let said = self.posted.iter().filter(|posted| !posted.known.shown);
        let said = said.map(|posted| (posted.part, posted.known.row));
        let parts = own.chain(said).filter(|(_, row)| rows.contains(row));
        let parts: BTreeSet<_> = parts.map(|part| part.0).collect();
        let because = parts.into_iter().map(|lit| self.db.says(lit));
        let Some(because) = because.collect::<Option<Vec<_>>>() else {
            return Ok(None);
        };
        // Ask once more, from these alone.
        let forms = Rc::clone(&self.db.forms);
        let alone: Vec<_> = because.iter().collect();
        let sure = Self::follows(&forms, &alone, &Formula::False, work)?;
        Ok(sure.then_some(because))
    }
}

impl<'q, 'a> Walk<'q, 'a> {
    fn new(core: &'q Core<'a>, state: &'q State, ask: &'q Sizes<'q, 'a>) -> Self {
        let nodes = core.db.equality.nodes();
        let (mut members, mut parts) = (BTreeMap::<_, Vec<_>>::new(), BTreeMap::new());
        for (node, (name, args)) in nodes.iter().enumerate() {
            members
                .entry(core.db.equality.class(node))
                .or_default()
                .push(node);
            if let [value] = args.as_slice()
                && core.db.forms.is_part(name.text())
            {
                parts.entry(*value).or_insert_with(Vec::new).push(node);
            }
        }
        Self {
            core,
            state,
            ask,
            members,
            parts,
        }
    }

    fn class(&self, node: Node) -> usize {
        self.core.db.equality.class(node)
    }

    // The value as it is written. Only the few that a reason names are made.
    fn term(&self, node: Node) -> Term<'a> {
        let (name, args) = &self.core.db.equality.nodes()[node];
        let given = self.ask.given.iter().find(|given| given.name == *name);
        match given.filter(|_| args.is_empty()) {
            Some(given) => given.clone(),
            None => Term::call(
                name.clone(),
                args.iter().map(|&arg| self.term(arg)).collect(),
            ),
        }
    }

    fn equal(&self, one: Node, other: Node) -> Option<Formula<'a>> {
        let [one, other] = [one, other].map(|node| self.term(node));
        (one != other).then_some(Formula::Atomic(Atom::Equal(one, other)))
    }

    fn compare(&self, arg: Node, given: Node, way: &[Step<'a>]) -> Size<'a> {
        if self.class(arg) == self.class(given) {
            return Size {
                relation: Relation::Same,
                because: self.equal(arg, given).into_iter().collect(),
            };
        }
        let class = self.class(arg);
        let found = way.iter().skip(1).position(|s| self.class(s.node) == class);
        let Some(found) = found.map(|at| at + 1) else {
            return Size {
                relation: Relation::Unknown,
                because: vec![],
            };
        };
        let mut because: Vec<_> = self.equal(way[found].node, arg).into_iter().collect();
        let mut at = Some(found);
        while let Some(step) = at {
            because.extend(way[step].because.iter().rev().cloned());
            at = way[step].before;
        }
        because.reverse();
        Size {
            relation: Relation::Smaller,
            because,
        }
    }

    // Everything below a value, nearest first. The value itself comes first.
    fn down(&self, given: Node) -> Vec<Step<'a>> {
        let mut steps = vec![Step {
            node: given,
            before: None,
            because: vec![],
        }];
        let mut seen = std::collections::BTreeSet::from([self.class(given)]);
        let mut at = 0;
        while at < steps.len() {
            let from = steps[at].node;
            let class = self.class(from);
            for &whole in &self.members[&class] {
                for (node, test) in self.below(whole, class) {
                    if seen.insert(self.class(node)) {
                        let because = self.equal(from, whole).into_iter().chain(test);
                        steps.push(Step {
                            node,
                            before: Some(at),
                            because: because.collect(),
                        });
                    }
                }
            }
            at += 1;
        }
        steps
    }

    // What is directly below this written value, and the test that says so.
    fn below(&self, whole: Node, class: usize) -> Vec<(Node, Option<Formula<'a>>)> {
        let (forms, term) = (&self.core.db.forms, &self.term(whole));
        if forms.of(term).is_some() {
            let args = self.core.db.equality.nodes()[whole].1.iter();
            return args.map(|&arg| (arg, None)).collect();
        }
        let Some(parts) = self.parts.get(&whole) else {
            return vec![];
        };
        let Some(kind) = (self.ask.kind)(term) else {
            return vec![];
        };
        let possible = self.possible(class, &kind);
        let mut found = vec![];
        for &part in parts {
            let name = self.core.db.equality.nodes()[part].0.clone();
            let has =
                |form: &&caffeine_language::forms::Form| form.parts.iter().any(|p| p.0 == name);
            let has: Vec<_> = forms.of_kind(&kind).filter(has).collect();
            let all = possible.iter().all(|f| has.iter().any(|h| h.name == *f));
            if !all || possible.is_empty() {
                continue;
            }
            let mut tests: Vec<_> = has.iter().map(|form| Forms::test(form, term)).collect();
            let test = match tests.len() {
                n if n == forms.of_kind(&kind).count() => None,
                1 => tests.pop(),
                _ => Some(Formula::Or(tests)),
            };
            found.push((part, test));
        }
        found
    }

    // The forms that the rows leave to the values of a class.
    fn possible(&self, class: usize, kind: &Type) -> Vec<Symbol<'a>> {
        let forms = &self.core.db.forms;
        let mut left: Vec<_> = forms.of_kind(kind).map(|form| form.name.clone()).collect();
        for &node in &self.members[&class] {
            let term = &self.term(node);
            if let Some(form) = forms.of(term) {
                left.retain(|name| *name == form.name);
                continue;
            }
            for form in forms.of_kind(kind) {
                let Some(test) = self.letter(term, &Forms::whole(form, term)) else {
                    continue;
                };
                if self.state.level(test) < NEVER {
                    left.retain(|name| *name == form.name);
                } else if self.state.level(!test) < NEVER {
                    left.retain(|name| *name != form.name);
                }
            }
        }
        left
    }

    fn letter(&self, value: &Term<'a>, whole: &Term<'a>) -> Option<Lit> {
        let (one, other) = if value <= whole {
            (value, whole)
        } else {
            (whole, value)
        };
        let atom = Atom::Equal(one.clone(), other.clone());
        self.core.db.atoms.get(&atom).copied()
    }
}

#[cfg(test)]
mod tests;
