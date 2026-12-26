//! What is true of every value of a data type, only for values that a line
//! writes.
//! [BarrettEtAl2007] C. Barrett, I. Shikanian and C. Tinelli, An Abstract
//! Decision Procedure for a Theory of Inductive Data Types (2007), §3.3,
//! rules Instantiate 1, Split 1 and Split 2. DOI 10.3233/SAT190028
//! There a branch is taken for each form. Here nothing branches: that a
//! value has one of its forms is a clause, and only what it forces counts.
//! A part of the wrong form is not a chosen value here. Nothing is known of
//! it, so rule Collapse 2 has no counterpart.
//! `v = A(y, ..)` is the same as "v is A, and each part of v is its y", and
//! `v is A` is short for `v = A(p(v), ..)`. Each clause here is true of all
//! values, so it needs no row. A value that nobody tests gets no parts, so
//! this ends. What follows from chains of equations is in `core/classes.rs`.
use super::letters::{FALSE, Letters, Lit, Owner, TRUE};
use super::seeds::Source;
use super::state::{Level, NEVER, State};
use super::sweep::{Evidence, Question, Seed, Trial};
use super::{Core, Exhausted, Usable};
use caffeine_language::forms::{Form, Forms};
use caffeine_language::syntax::{Atom, Term};
use caffeine_language::types::{Symbol, Type};
use std::rc::Rc;

impl<'a> Letters<'a> {
    /// `A(x, ..) is A`, and it is no other form.
    pub(super) fn is(&mut self, value: &Term<'a>, whole: &Term<'a>) -> Lit {
        match self.forms.of(value) {
            Some(form) if form.name == whole.name => TRUE,
            Some(_) => FALSE,
            None => self.atom(&Atom::Equal(value.clone(), whole.clone())),
        }
    }

    /// What a new equation says if one of its sides is written in a form.
    pub(super) fn relate(&mut self, lit: Lit, left: &Term<'a>, right: &Term<'a>) {
        let forms = Rc::clone(&self.forms);
        let (value, form, written) = match (forms.of(left), forms.of(right)) {
            (Some(one), Some(other)) if one.name != other.name => {
                return self.clause(vec![!lit], Owner::Data);
            }
            (Some(_), Some(_)) => {
                let pairs = left.args.iter().flatten().zip(right.args.iter().flatten());
                let parts = pairs.map(|(a, b)| self.atom(&Atom::Equal(a.clone(), b.clone())));
                let parts = parts.collect();
                return self.whole(lit, parts);
            }
            (Some(form), None) => (right, form, left),
            (None, Some(form)) => (left, form, right),
            (None, None) => return,
        };
        self.split(value, &form.kind);
        let test = self.is(value, &Forms::whole(form, value));
        if test == lit {
            return;
        }
        let mut parts = vec![test];
        for (part, says) in form.parts.iter().zip(written.args.iter().flatten()) {
            parts.push(self.atom(&Atom::Equal(value.part(&part.0), says.clone())));
        }
        self.whole(lit, parts);
    }

    // The whole gives each part, and all the parts give the whole.
    fn whole(&mut self, lit: Lit, mut parts: Vec<Lit>) {
        parts.retain(|&part| part != TRUE);
        parts.sort_unstable();
        parts.dedup();
        for &part in &parts {
            self.clause(vec![!lit, part], Owner::Data);
        }
        parts.iter_mut().for_each(|part| *part = !*part);
        parts.push(lit);
        self.clause(parts, Owner::Data);
    }

    fn split(&mut self, value: &Term<'a>, kind: &Type) {
        let Some(tested) = self.test(value) else {
            return;
        };
        let forms = Rc::clone(&self.forms);
        let one = forms.of_kind(kind);
        let one = one.map(|form| self.is(value, &Forms::whole(form, value)));
        let one = std::iter::once(!tested).chain(one).collect();
        self.clause(one, Owner::Data);
    }
}

/// What a heading asks of one value.
#[derive(Clone)]
pub enum Shape<'a> {
    Any,
    Form(Symbol<'a>, Vec<Self>),
}

/// The values of a `match` with their types, and its headings in order.
pub struct Cases<'a> {
    pub values: Vec<(Term<'a>, Type<'a>)>,
    pub headings: Vec<Vec<Shape<'a>>>,
}

// A value that some heading asks about, and all that is asked of it.
#[derive(Clone)]
struct Test<'a> {
    value: Term<'a>,
    kind: Type<'a>,
    asked: Vec<Shape<'a>>,
}

// The question so far: the forms supposed, and what has been shown.
struct Cover<'q, 'a> {
    forms: Rc<Forms<'a>>,
    cases: &'q Cases<'a>,
    usable: Usable<'q>,
    floor: Level,
    given: Vec<(Term<'a>, Symbol<'a>, Lit)>,
    level: Level,
    evidence: Evidence,
    gaps: Vec<String>,
}

// A note names no more than this many missing forms.
const GAPS: usize = 4;

impl<'a> Core<'a> {
    /// Whether the headings of a `match` cover everything: value by value,
    /// form by form. Else say what is missing. The answer does not depend on
    /// the order of the values.
    /// [Maranget2007] L. Maranget, Warnings for Pattern Matching (2007),
    /// §3.1, the matrices S(c, P), and §5, algorithm I, for the missing form.
    /// Sections as in the author's preprint. DOI 10.1017/S0956796807006223
    /// Adapted: every form of the type is tried, up to GAPS gaps are kept,
    /// and a case that no heading names is a gap only if the rows do not
    /// exclude it. The paper has no such rows, see `refuted`.
    pub(super) fn cover_forms(
        &mut self,
        state: &mut State,
        cases: &Cases<'a>,
        (floor, usable): (Level, Usable),
        work: &mut usize,
    ) -> Result<Result<Source, Vec<String>>, Exhausted> {
        let mut cover = Cover {
            forms: Rc::clone(&self.db.forms),
            cases,
            usable,
            floor,
            given: vec![],
            level: floor,
            evidence: Evidence::default(),
            gaps: vec![],
        };
        let columns = cases.values.iter().enumerate();
        let tests = columns.map(|(at, (value, kind))| Test {
            value: value.clone(),
            kind: kind.clone(),
            asked: cases.headings.iter().map(|row| row[at].clone()).collect(),
        });
        let tests = tests.collect();
        let done = self.covered_by(state, &mut cover, tests, cases.headings.clone(), work);
        if !cover.gaps.is_empty() {
            return Ok(Err(cover.gaps));
        }
        done?;
        let seed = Seed {
            lit: TRUE,
            level: cover.level,
            row: None,
        };
        Ok(Ok(Source {
            seeds: vec![seed],
            evidence: cover.evidence,
        }))
    }

    fn covered_by(
        &mut self,
        state: &mut State,
        cover: &mut Cover<'_, 'a>,
        mut tests: Vec<Test<'a>>,
        mut headings: Vec<Vec<Shape<'a>>>,
        work: &mut usize,
    ) -> Result<(), Exhausted> {
        super::state::spend(work, 1 + headings.len() * (1 + tests.len()))?;
        let any = |shape: &Shape| matches!(shape, Shape::Any);
        if headings.iter().any(|row| row.iter().all(any)) {
            return Ok(());
        }
        if headings.is_empty() {
            if !self.refuted(state, cover, &tests, work)? {
                cover.gaps.push(cover.gap());
            }
            return Ok(());
        }
        // Some heading still asks for a form, so a test is left.
        let test = tests.remove(0);
        let column: Vec<_> = headings.iter_mut().map(|row| row.remove(0)).collect();
        if test.asked.iter().all(any) {
            return self.covered_by(state, cover, tests, headings, work);
        }
        let forms = Rc::clone(&self.db.forms);
        for form in forms.of_kind(&test.kind) {
            let mut next = test.inside(form);
            next.extend(tests.iter().cloned());
            let rows = column.iter().zip(&headings).filter_map(|(shape, rest)| {
                let mut row = shape.inside(form)?;
                row.extend(rest.iter().cloned());
                Some(row)
            });
            let rows = rows.collect();
            self.suppose(cover, form, &test.value);
            self.covered_by(state, cover, next, rows, work)?;
            cover.given.pop();
            if cover.gaps.len() >= GAPS {
                break;
            }
        }
        Ok(())
    }

    fn suppose(&mut self, cover: &mut Cover<'_, 'a>, form: &Form<'a>, value: &Term<'a>) {
        let lit = self.db.is(value, &Forms::whole(form, value));
        cover.given.push((value.clone(), form.name.clone(), lit));
    }

    // Whether the rows exclude the forms supposed. If they do not at once,
    // the values not yet looked at may still settle it.
    // Local derivation, not in [Maranget2007]: rows of the proof can exclude
    // forms. The forms supposed are denied together and forced. If that is
    // not enough, the values left are split too. Each split names all forms
    // of its type, so nothing is missed.
    fn refuted(
        &mut self,
        state: &mut State,
        cover: &mut Cover<'_, 'a>,
        tests: &[Test<'a>],
        work: &mut usize,
    ) -> Result<bool, Exhausted> {
        let given = cover.given.iter().map(|given| given.2).collect();
        let claim = !self.db.and(given);
        if claim == TRUE {
            return Ok(true);
        }
        let ask = Question {
            seeds: &[],
            floor: cover.floor,
            mark_denial: false,
            usable: cover.usable,
        };
        let proof = Trial::new(state, &ask, work).prove(&mut self.db, claim)?;
        if proof.plain < NEVER {
            cover.level = cover.level.max(proof.plain);
            cover.evidence.include(&proof.plain_evidence);
            return Ok(true);
        }
        let Some((test, rest)) = tests.split_first() else {
            return Ok(false);
        };
        if test.asked.iter().all(|shape| matches!(shape, Shape::Any)) {
            return self.refuted(state, cover, rest, work);
        }
        let forms = Rc::clone(&self.db.forms);
        for form in forms.of_kind(&test.kind) {
            let mut next = test.inside(form);
            next.extend(rest.iter().cloned());
            self.suppose(cover, form, &test.value);
            let done = self.refuted(state, cover, &next, work)?;
            cover.given.pop();
            if !done {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

impl<'a> Test<'a> {
    // The parts of this value, once it has this form.
    fn inside(&self, form: &Form<'a>) -> Vec<Self> {
        let rows: Vec<_> = self.asked.iter().filter_map(|s| s.inside(form)).collect();
        let parts = form.parts.iter().enumerate();
        let parts = parts.map(|(at, part)| Self {
            value: self.value.part(&part.0),
            kind: part.1.clone(),
            asked: rows.iter().map(|row| row[at].clone()).collect(),
        });
        parts.collect()
    }
}

impl<'a> Shape<'a> {
    // What this asks of the parts, or none for another form.
    fn inside(&self, form: &Form<'a>) -> Option<Vec<Self>> {
        match self {
            Self::Any => Some(vec![Self::Any; form.parts.len()]),
            Self::Form(name, parts) if *name == form.name => Some(parts.clone()),
            Self::Form(..) => None,
        }
    }
}

impl<'a> Cover<'_, 'a> {
    // The forms supposed, written as a heading.
    fn gap(&self) -> String {
        let values = self.cases.values.iter();
        let shown: Vec<_> = values.map(|(value, _)| self.shown(value)).collect();
        shown.join(", ")
    }

    fn shown(&self, value: &Term<'a>) -> String {
        let Some(given) = self.given.iter().find(|given| given.0 == *value) else {
            return "_".to_owned();
        };
        let form = self.forms.form(&given.1).expect("a form");
        let parts = form
            .parts
            .iter()
            .map(|part| self.shown(&value.part(&part.0)));
        let parts: Vec<_> = parts.collect();
        match parts.is_empty() {
            true => given.1.to_string(),
            false => format!("{}({})", given.1, parts.join(", ")),
        }
    }
}
