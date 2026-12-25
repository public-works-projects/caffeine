//! Where a part such as `answer(o)` may be written: only where `o` is known
//! to have a form with that part. Local derivation: one walk from the inside
//! out. Each piece says which forms every value still has if the piece is
//! true, and which if it is false. In `A and B` each side relies on the
//! other being true, and in `A or B` on its being false. Then the truth of
//! the whole never depends on a part that is not there.
//! Compare [DarvasMehtaRudich2008] Á. Darvas, F. Mehta and A. Rudich,
//! Efficient Well-Definedness Checking (2008), §3.1, transformers T and F.
//! DOI 10.1007/978-3-540-71070-7_8. Both also read a formula once as true
//! and once as false, in either order. Here sets of forms are kept instead
//! of a condition to prove, and `v = A(..)` is false for another form of v
//! even if a part in it is missing.
use caffeine_language::check::Signature;
use caffeine_language::forms::Forms;
use caffeine_language::syntax::{Atom, Formula, Parameter, Term};
use std::collections::{BTreeMap, BTreeSet};

type Names<'a> = BTreeSet<&'a str>;
// The forms that a value can still have.
type Known<'a> = BTreeMap<Term<'a>, Names<'a>>;

/// A part of a value that may lack it.
#[derive(Clone)]
pub struct Need<'a> {
    pub part: &'a str,
    pub value: Term<'a>,
    /// The forms that have the part.
    pub has: Names<'a>,
    known: Option<Names<'a>>,
}

#[derive(Default)]
struct Piece<'a> {
    yes: Known<'a>,
    no: Known<'a>,
    needs: Vec<Need<'a>>,
}

pub struct Guard<'g, 'a> {
    pub signature: &'g Signature<'a>,
    pub locals: &'g [Parameter<'a>],
}

fn meet<'a>(one: &Known<'a>, other: &Known<'a>) -> Known<'a> {
    let mut all = one.clone();
    for (value, forms) in other {
        let known = all.entry(value.clone()).or_insert_with(|| forms.clone());
        known.retain(|form| forms.contains(form));
    }
    all
}

fn join<'a>(one: &Known<'a>, other: &Known<'a>) -> Known<'a> {
    let both = one.iter().filter_map(|(value, forms)| {
        let more = other.get(value)?;
        Some((value.clone(), forms.union(more).copied().collect()))
    });
    both.collect()
}

fn narrow<'a>(needs: Vec<Need<'a>>, known: &Known<'a>) -> Vec<Need<'a>> {
    let left = needs.into_iter().filter_map(|mut need| {
        if let Some(forms) = known.get(&need.value) {
            let mut forms = forms.clone();
            forms.retain(|form| need.known.as_ref().is_none_or(|old| old.contains(form)));
            need.known = Some(forms);
        }
        need.open().then_some(need)
    });
    left.collect()
}

impl Need<'_> {
    /// `v is A or v is B`, for the forms that have the part.
    pub fn tests(&self) -> String {
        let tests = self.has.iter();
        let tests: Vec<_> = tests
            .map(|form| format!("{} is {form}", self.value))
            .collect();
        tests.join(" or ")
    }

    fn open(&self) -> bool {
        self.known.as_ref().is_none_or(|k| !k.is_subset(&self.has))
    }
}

impl<'a> Guard<'_, 'a> {
    /// The parts in a formula that it does not itself allow.
    pub fn needs(&self, formula: &Formula<'a>) -> Vec<Need<'a>> {
        self.walk(formula).needs
    }

    /// The same for a term alone, as in the inputs of a rule.
    pub fn parts(&self, term: &Term<'a>, out: &mut Vec<Need<'a>>) {
        // A name from a heading stands where its form is supposed.
        if term.short.is_some() {
            return;
        }
        for arg in term.args.iter().flatten() {
            self.parts(arg, out);
        }
        let forms = &self.signature.forms;
        if let Some([value]) = term.args.as_deref()
            && !self.signature.symbols.contains_key(term.name)
            && let Some(kind) = self.signature.kind(value, self.locals)
        {
            let all = forms.of_kind(kind);
            let has = all.filter(|form| form.parts.iter().any(|part| part.0 == term.name));
            let need = Need {
                part: term.name,
                value: value.clone(),
                has: has.map(|form| form.name).collect(),
                known: Some(match forms.of(value) {
                    Some(form) => Names::from([form.name]),
                    None => forms.of_kind(kind).map(|form| form.name).collect(),
                }),
            };
            if need.open() {
                out.push(need);
            }
        }
    }

    fn walk(&self, formula: &Formula<'a>) -> Piece<'a> {
        match formula {
            Formula::Atomic(atom) => self.atom(atom),
            Formula::False => Piece::default(),
            Formula::Not(inner) => self.walk(inner).turned(),
            Formula::And(parts) => {
                let mut parts = parts.iter().map(|part| self.walk(part));
                let first = parts.next().unwrap_or_default();
                parts.fold(first, Piece::and)
            }
            Formula::Or(parts) => {
                let mut parts = parts.iter().map(|part| self.walk(part).turned());
                let first = parts.next().unwrap_or_default();
                parts.fold(first, Piece::and).turned()
            }
            Formula::Implies(head, tail) => {
                let tail = self.walk(tail).turned();
                self.walk(head).and(tail).turned()
            }
            Formula::Iff(left, right) => self.walk(left).iff(self.walk(right)),
        }
    }

    fn atom(&self, atom: &Atom<'a>) -> Piece<'a> {
        let mut piece = Piece::default();
        let forms = &self.signature.forms;
        match atom {
            Atom::Predicate(term) => {
                for arg in term.args.iter().flatten() {
                    self.parts(arg, &mut piece.needs);
                }
            }
            Atom::Equal(left, right) => {
                self.parts(left, &mut piece.needs);
                self.parts(right, &mut piece.needs);
                // `v = A(..)` is false for any other form of v, whatever
                // stands in it. So it is as good as `v is A`.
                for (value, written) in [(left, right), (right, left)] {
                    if let Some(form) = forms.of(written)
                        && forms.of(value).is_none()
                    {
                        let whole = *written == Forms::whole(form, value);
                        piece.test(forms, value, (form.name, form.kind), whole);
                    }
                }
            }
            Atom::Is(value, whole) => {
                self.parts(value, &mut piece.needs);
                if let Some(form) = forms.of(whole) {
                    piece.test(forms, value, (form.name, form.kind), true);
                }
            }
        }
        piece.needs = narrow(piece.needs, &piece.yes);
        piece
    }
}

impl<'a> Piece<'a> {
    fn test(&mut self, forms: &Forms<'a>, value: &Term<'a>, form: (&'a str, &str), whole: bool) {
        self.yes.insert(value.clone(), Names::from([form.0]));
        if whole {
            let others = forms.of_kind(form.1).map(|form| form.name);
            let others = others.filter(|name| *name != form.0).collect();
            self.no.insert(value.clone(), others);
        }
    }

    fn turned(self) -> Self {
        Self {
            yes: self.no,
            no: self.yes,
            needs: self.needs,
        }
    }

    fn and(self, other: Self) -> Self {
        let mut needs = narrow(self.needs, &other.yes);
        needs.extend(narrow(other.needs, &self.yes));
        Self {
            yes: meet(&self.yes, &other.yes),
            no: join(&self.no, &other.no),
            needs,
        }
    }

    // Each side is read twice: with the other true, and with it false.
    fn iff(self, other: Self) -> Self {
        let (ab, ba) = (join(&self.no, &other.yes), join(&other.no, &self.yes));
        let first = join(&meet(&other.no, &ba), &meet(&other.yes, &ab));
        let second = join(&meet(&self.no, &ab), &meet(&self.yes, &ba));
        let mut needs = narrow(self.needs, &first);
        needs.extend(narrow(other.needs, &second));
        let no = join(&meet(&self.yes, &other.no), &meet(&other.yes, &self.no));
        Self {
            yes: meet(&ab, &ba),
            no,
            needs,
        }
    }
}
