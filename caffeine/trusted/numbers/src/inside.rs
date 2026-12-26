//! Putting one thing in the place of another, inside a product: an equal, or
//! something larger or smaller. Only what the named facts say is put in.
use crate::int::Int;
use crate::plan::{Planner, Step, known};
use crate::poly::Poly;
use crate::truth::Row;
use crate::{Exhausted, Work};
use caffeine_language::syntax::{Atom, Formula, Term};

// A thing between two others: by how much it grows, and what it is
// multiplied by meanwhile.
type Change = (Poly, Poly);

// More places than this in one line are not looked at.
const PLACES: usize = 24;

impl<'a> Planner<'_, 'a> {
    /// `x*x = 144 by x = 12`: each equation gives one of its atoms, which is
    /// then replaced wherever it stands inside a product.
    pub(crate) fn equals(
        &mut self,
        rows: &mut Vec<Row>,
        facts: usize,
        steps: &mut Vec<Step>,
        work: &mut Work,
    ) -> Result<(), Exhausted> {
        // The newest form of each row. A row becomes at most one new row for
        // each equation.
        let mut newest: Vec<usize> = (0..rows.len()).collect();
        for at in 0..facts {
            let Row::Zero(p) = rows[newest[at]].clone() else {
                continue;
            };
            let Some((atom, sign)) = p.lone() else {
                continue;
            };
            let own = newest[at];
            for place in &mut newest {
                let (Row::AtLeastZero(q) | Row::Zero(q)) = &rows[*place] else {
                    continue;
                };
                if *place == own || !q.multiplies(atom) {
                    continue;
                }
                // q - times*p has the atom nowhere.
                let (times, rest) = q.replace(atom, &p, &sign, work)?;
                let row = match &rows[*place] {
                    Row::Zero(_) => Row::Zero(rest),
                    _ => Row::AtLeastZero(rest),
                };
                rows.push(Row::Zero(p.times(&times, work)?));
                steps.push(Step::Scale(own, times));
                let from = (*place, rows.len() - 1);
                *place = rows.len();
                rows.push(row);
                steps.push(Step::Less(from.0, from.1));
            }
        }
        Ok(())
    }

    /// `n*n >= 5*n by n >= 5`: where the two sides of the claim differ, and
    /// where a fact speaks of a factor.
    pub(crate) fn inside(
        &mut self,
        rows: &mut Vec<Row>,
        steps: &mut Vec<Step>,
        work: &mut Work,
    ) -> Result<(), Exhausted> {
        let Formula::Atomic(Atom::Predicate(Term {
            args: Some(args), ..
        })) = self.claim
        else {
            return Ok(());
        };
        let [left, right] = args.as_slice() else {
            return Ok(());
        };
        let mut said = vec![];
        for at in 0..self.facts.len() {
            if let [a, b] = self.sides(at, work)?.as_slice() {
                said.push((a.clone(), b.clone()));
                said.push((b.clone(), a.clone()));
            }
        }
        for side in [left, right] {
            self.signs(side, rows, steps, work)?;
        }
        let mut found = vec![];
        self.differ((left, right), &mut found, work)?;
        for side in [left, right] {
            self.factors(side, &said, &mut found, work)?;
        }
        for (gap, keep) in found {
            let mut signed = None;
            for gap in [gap.clone(), gap.negated()] {
                // At least 1 says more, and `n*n > 5*n by n > 5` needs it.
                for gap in [gap.minus(&Poly::number(1), work)?, gap] {
                    if signed.is_none()
                        && let Some(row) = known(rows, &gap, steps, work)?
                    {
                        signed = Some((gap, row));
                    }
                }
            }
            let Some((gap, one)) = signed else {
                continue;
            };
            for keep in [keep.clone(), keep.negated()] {
                if let Some(other) = known(rows, &keep, steps, work)? {
                    rows.push(Row::AtLeastZero(gap.times(&keep, work)?));
                    steps.push(Step::Times(one, other));
                }
            }
        }
        Ok(())
    }

    // The sign of each product in the claim, if that of its factors is known.
    fn signs(
        &mut self,
        term: &Term<'a>,
        rows: &mut Vec<Row>,
        steps: &mut Vec<Step>,
        work: &mut Work,
    ) -> Result<(), Exhausted> {
        if !matches!(term.name.text(), "+" | "-" | "*") {
            return Ok(());
        }
        for inner in term.args.iter().flatten() {
            self.signs(inner, rows, steps, work)?;
        }
        if let ("*", Some([a, b])) = (term.name.text(), factors(term))
            && steps.len() < PLACES
        {
            let (a, b) = (self.atoms.poly(a, work)?, self.atoms.poly(b, work)?);
            if let Some(one) = known(rows, &a, steps, work)?
                && let Some(other) = known(rows, &b, steps, work)?
            {
                rows.push(Row::AtLeastZero(a.times(&b, work)?));
                steps.push(Step::Times(one, other));
            }
        }
        Ok(())
    }

    // The sides have the same shape, and a factor differs.
    fn differ(
        &mut self,
        (left, right): (&Term<'a>, &Term<'a>),
        found: &mut Vec<Change>,
        work: &mut Work,
    ) -> Result<(), Exhausted> {
        if left.name != right.name {
            return Ok(());
        }
        if let (Some([a, c]), Some([b, d])) = (factors(left), factors(right)) {
            // First inside the factors: `x*z*a <= y*z*a` needs `x*z <= y*z`.
            self.differ((a, b), found, work)?;
            self.differ((c, d), found, work)?;
            let mut poly = |term| self.atoms.poly(term, work);
            let (a, b, c, d) = (poly(a)?, poly(b)?, poly(c)?, poly(d)?);
            for (from, to, keep) in [(&a, &b, &c), (&c, &d, &b), (&a, &b, &d), (&c, &d, &a)] {
                add(found, to.minus(from, work)?, keep);
            }
        } else if matches!(left.name.text(), "+" | "-") {
            let pairs = left.args.iter().flatten().zip(right.args.iter().flatten());
            for pair in pairs {
                self.differ(pair, found, work)?;
            }
        }
        Ok(())
    }

    // A fact names a factor on one side. The other side takes its place, first
    // for one factor and then for both.
    fn factors(
        &mut self,
        term: &Term<'a>,
        said: &[(Poly, Poly)],
        found: &mut Vec<Change>,
        work: &mut Work,
    ) -> Result<(), Exhausted> {
        if let Some([a, b]) = factors(term) {
            let (a, b) = (self.atoms.poly(a, work)?, self.atoms.poly(b, work)?);
            for (from, to) in said {
                for (one, other) in [(&a, &b), (&b, &a)] {
                    if from != one {
                        continue;
                    }
                    add(found, to.minus(from, work)?, other);
                    for (_, last) in said.iter().filter(|next| next.0 == *other) {
                        add(found, to.minus(from, work)?, last);
                    }
                }
            }
        }
        if matches!(term.name.text(), "+" | "-" | "*") {
            for inner in term.args.iter().flatten() {
                self.factors(inner, said, found, work)?;
            }
        }
        Ok(())
    }
}

fn add(found: &mut Vec<Change>, gap: Poly, keep: &Poly) {
    let change = (gap, keep.clone());
    if change.0 != Poly::default() && found.len() < PLACES && !found.contains(&change) {
        found.push(change);
    }
}

// `a*b`, or `a^2` as `a*a`.
fn factors<'t, 'a>(term: &'t Term<'a>) -> Option<[&'t Term<'a>; 2]> {
    match (term.name.text(), term.args.as_deref()?) {
        ("*", [a, b]) => Some([a, b]),
        ("^", [a, two]) if two.name.text() == "2" => Some([a, a]),
        _ => None,
    }
}

impl Poly {
    // An atom that stands once, alone, and one time or minus one time, so
    // that the equation says what it is.
    fn lone(&self) -> Option<(u32, Int)> {
        let mut parts = self.parts();
        parts.find_map(|(product, n)| match product.as_slice() {
            &[(atom, 1)] if n.is_unit() && !self.multiplies(atom) => Some((atom, n.clone())),
            _ => None,
        })
    }

    // Whether the atom stands in a product with another or with itself.
    fn multiplies(&self, atom: u32) -> bool {
        self.parts().any(|(product, _)| {
            product.iter().any(|part| part.0 == atom) && *product != [(atom, 1)]
        })
    }

    // `sign*atom + r = 0` is the equation p. Gives t and `self - t*p`, in
    // which the atom is gone.
    fn replace(
        &self,
        atom: u32,
        p: &Self,
        sign: &Int,
        work: &mut Work,
    ) -> Result<(Self, Self), Exhausted> {
        let (mut times, mut rest) = (Self::default(), self.clone());
        loop {
            // The highest power first. Each round lowers it by one.
            let power = |part: &(u32, u32)| (part.0 == atom).then_some(part.1);
            let highest = rest
                .parts()
                .filter_map(|(product, _)| product.iter().find_map(power));
            let Some(highest) = highest.max() else {
                return Ok((times, rest));
            };
            let mut round = Self::default();
            for (product, n) in rest.parts() {
                if !product.contains(&(atom, highest)) {
                    continue;
                }
                let mut less = product.clone();
                less.retain(|part| part.0 != atom);
                if highest > 1 {
                    less.push((atom, highest - 1));
                    less.sort_unstable();
                }
                round = round.plus(&n.times(sign), &Self::single(less), work)?;
            }
            rest = rest.minus(&round.times(p, work)?, work)?;
            times = times.plus(&Int::from(1), &round, work)?;
        }
    }
}
