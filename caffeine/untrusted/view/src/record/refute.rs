//! [CruzFilipeEtAl2017] §3. Suppose the place, deny the claim and force. A
//! part that is still open is tried both ways. Only the steps behind a clash
//! are kept, and a case that its clash never used is dropped.
use super::Outcome;
use super::equal;
use super::things::{Lit, Thing, Things};
use std::collections::{BTreeMap, BTreeSet};

/// A literal known from the start, with the step that says so.
pub(super) type Known = (Lit, String);

struct Step {
    lit: Lit,
    // Nothing for what the row or the case supposes.
    text: Option<String>,
    premises: Vec<Lit>,
}

/// Steps that end in a clash, and what they need from further out.
struct Clash {
    steps: Vec<String>,
    needs: BTreeSet<Lit>,
}

pub(super) struct Refute<'t, 'a> {
    pub things: &'t mut Things<'a>,
    rows: Vec<(usize, (Lit, Lit))>,
    // The formulas in question, each with those it is a part of.
    within: BTreeMap<Lit, Vec<Lit>>,
    signs: BTreeMap<Lit, bool>,
    steps: Vec<Step>,
    read: usize,
    clash: Option<Clash>,
    work: usize,
}

// Forced literals for one row. Far more than any checked row has needed.
const WORK: usize = 4_194_304;
// How many open parts are tried before one is chosen.
const TRIED: usize = 24;

impl<'t, 'a> Refute<'t, 'a> {
    pub fn new(things: &'t mut Things<'a>, rows: Vec<(usize, (Lit, Lit))>) -> Self {
        Self {
            things,
            rows,
            within: BTreeMap::new(),
            signs: BTreeMap::new(),
            steps: vec![],
            read: 0,
            clash: None,
            work: WORK,
        }
    }

    pub fn prove(mut self, place: Lit, claim: Lit, known: Vec<Known>) -> Outcome<Vec<String>> {
        if place == claim {
            return Ok(vec![]);
        }
        let ends = self.rows.iter().flat_map(|row| [row.1.0, row.1.1]);
        let ends: Vec<_> = ends.chain([place, claim]).collect();
        ends.into_iter().for_each(|lit| self.admit(lit));
        for lit in [place, -claim] {
            if lit != 0 {
                self.suppose(lit);
            }
        }
        for (lit, text) in known {
            self.admit(lit);
            self.know(lit, text, vec![]);
        }
        for row in 0..self.rows.len() {
            self.use_row(row);
        }
        let formulas: Vec<_> = self.within.keys().copied().collect();
        formulas.into_iter().for_each(|lit| self.define(lit));
        let clash = self.solve(0)?;
        Ok(clash.steps)
    }

    /// Take up a formula and all its parts.
    fn admit(&mut self, lit: Lit) {
        let lit = lit.abs();
        if lit == 0 || self.within.contains_key(&lit) {
            return;
        }
        self.within.insert(lit, vec![]);
        for part in self.parts(lit) {
            self.admit(part);
            let within = self.within.get_mut(&part.abs()).expect("admitted");
            within.push(lit);
        }
    }

    fn parts(&self, lit: Lit) -> Vec<Lit> {
        match self.things.get(lit) {
            Thing::And(parts) => parts.clone(),
            Thing::Iff(left, right) => vec![*left, *right],
            _ => vec![],
        }
    }

    pub fn formulas(&self) -> impl Iterator<Item = Lit> {
        self.within.keys().copied()
    }

    pub fn is(&self, lit: Lit) -> Option<bool> {
        let sign = *self.signs.get(&lit.abs())?;
        Some(sign == (lit > 0))
    }

    fn holds(&self, lit: Lit) -> bool {
        lit == 0 || self.is(lit) == Some(true)
    }

    pub fn clashed(&self) -> bool {
        self.clash.is_some()
    }

    fn suppose(&mut self, lit: Lit) {
        self.signs.insert(lit.abs(), lit > 0);
        self.steps.push(Step {
            lit,
            text: None,
            premises: vec![],
        });
    }

    /// One more step. It is a clash if the opposite is known.
    pub fn know(&mut self, lit: Lit, text: String, premises: Vec<Lit>) {
        if self.clashed() || self.is(lit) == Some(true) {
            return;
        }
        self.work = self.work.saturating_sub(1);
        if self.is(lit) == Some(false) {
            let mut needs: BTreeSet<_> = premises.into_iter().collect();
            needs.insert(-lit);
            let steps = vec![text];
            self.clash = Some(Clash { steps, needs });
            return;
        }
        self.signs.insert(lit.abs(), lit > 0);
        self.steps.push(Step {
            lit,
            text: Some(text),
            premises,
        });
    }

    // Everything the definitions and the rows add to what is known.
    fn force(&mut self) {
        while self.read < self.steps.len() && !self.clashed() && self.work > 0 {
            let lit = self.steps[self.read].lit;
            self.read += 1;
            self.define(lit.abs());
            for whole in self.within.get(&lit.abs()).cloned().unwrap_or_default() {
                self.define(whole);
            }
            for at in 0..self.rows.len() {
                let (_, (place, claim)) = self.rows[at];
                if place.abs() == lit.abs() || claim.abs() == lit.abs() {
                    self.use_row(at);
                }
            }
        }
    }

    fn use_row(&mut self, at: usize) {
        let (row, (place, claim)) = self.rows[at];
        let text = format!("use {row}");
        if self.holds(place) {
            let premises = (place != 0).then_some(place).into_iter().collect();
            self.know(claim, text, premises);
        } else if self.is(claim) == Some(false) {
            self.know(-place, text, vec![-claim]);
        }
    }

    fn define(&mut self, whole: Lit) {
        match self.things.get(whole) {
            Thing::And(parts) => self.define_and(whole, &parts.clone()),
            &Thing::Iff(left, right) => {
                let three = [whole, left, right];
                for own in 0..3 {
                    let other = |i: usize| three[(own + i) % 3];
                    let (Some(a), Some(b)) = (self.is(other(1)), self.is(other(2))) else {
                        continue;
                    };
                    let lit = if a == b { three[own] } else { -three[own] };
                    let premises = [(other(1), a), (other(2), b)];
                    let premises = premises.map(|(l, sign)| if sign { l } else { -l });
                    self.know(lit, format!("def {lit} {whole}"), premises.to_vec());
                }
            }
            _ => {}
        }
    }

    fn define_and(&mut self, whole: Lit, parts: &[Lit]) {
        if self.holds(whole) {
            for &part in parts {
                self.know(part, format!("def {part} {whole}"), vec![whole]);
            }
            return;
        }
        if let Some(part) = parts.iter().find(|&&part| self.is(part) == Some(false)) {
            self.know(-whole, format!("def -{whole} {whole}"), vec![-part]);
            return;
        }
        let open: BTreeSet<_> = parts.iter().filter(|&&p| !self.holds(p)).collect();
        let open: Vec<Lit> = open.into_iter().copied().collect();
        let rest = parts.iter().copied().filter(|part| !open.contains(part));
        match open[..] {
            [] => self.know(whole, format!("def {whole} {whole}"), rest.collect()),
            [last] if self.is(whole) == Some(false) => {
                let premises = rest.chain([-whole]).collect();
                self.know(-last, format!("def {} {whole}", -last), premises);
            }
            _ => {}
        }
    }

    // Force, then compare terms, until neither adds anything.
    fn settle(&mut self) {
        loop {
            self.force();
            let before = self.steps.len();
            if self.clashed() || self.work == 0 {
                return;
            }
            equal::close(self);
            if self.steps.len() == before && !self.clashed() {
                return;
            }
        }
    }

    fn forget(&mut self, base: usize) {
        for step in self.steps.drain(base..) {
            self.signs.remove(&step.lit.abs());
        }
        self.read = base;
        self.clash = None;
    }

    fn solve(&mut self, base: usize) -> Outcome<Clash> {
        self.settle();
        if self.work == 0 {
            return Err("too much work".into());
        }
        let clash = match self.clash.take() {
            Some(clash) => clash,
            None => {
                let Some(lit) = self.choose() else {
                    return Err("the stated evidence is not enough".into());
                };
                self.cut(lit)?
            }
        };
        Ok(self.keep(base, clash))
    }

    fn case(&mut self, lit: Lit) -> Outcome<Clash> {
        let base = self.steps.len();
        self.read = base;
        self.suppose(lit);
        let clash = self.solve(base)?;
        self.forget(base);
        Ok(clash)
    }

    fn cut(&mut self, lit: Lit) -> Outcome<Clash> {
        let first = self.case(lit)?;
        if !first.needs.contains(&lit) {
            return Ok(first);
        }
        let second = self.case(-lit)?;
        if !second.needs.contains(&-lit) {
            return Ok(second);
        }
        let mut steps = vec![format!("cut {lit}")];
        steps.extend(first.steps);
        steps.extend(second.steps);
        let mut needs = first.needs;
        needs.extend(second.needs);
        needs.retain(|need| need.abs() != lit.abs());
        Ok(Clash { steps, needs })
    }

    // The steps since `base` that the clash rests on, in order.
    fn keep(&self, base: usize, mut clash: Clash) -> Clash {
        let mut kept = vec![];
        for step in self.steps[base..].iter().rev() {
            if let Some(text) = &step.text
                && clash.needs.remove(&step.lit)
            {
                kept.push(text.clone());
                clash.needs.extend(&step.premises);
            }
        }
        kept.reverse();
        kept.append(&mut clash.steps);
        clash.steps = kept;
        clash
    }

    // An open part of something known. One that clashes at once is best,
    // since only its other case remains. Then the one that forces most.
    fn choose(&mut self) -> Option<Lit> {
        let mut best = None;
        for lit in self.open_parts().into_iter().take(TRIED) {
            let mut forced = [0, 0];
            for (at, lit) in [lit, -lit].into_iter().enumerate() {
                let base = self.steps.len();
                self.read = base;
                self.suppose(lit);
                self.force();
                forced[at] = self.steps.len() - base;
                let clashed = self.clashed();
                self.forget(base);
                if clashed {
                    return Some(lit);
                }
            }
            let score = forced[0].saturating_mul(forced[1]);
            if best.is_none_or(|(most, _)| score > most) {
                best = Some((score, lit));
            }
        }
        best.map(|(_, lit)| lit)
    }

    fn open_parts(&self) -> Vec<Lit> {
        let mut found = vec![];
        let open = |lit: &Lit| *lit != 0 && self.is(*lit).is_none();
        for (_, (place, claim)) in &self.rows {
            found.extend([-place, *claim].into_iter().filter(open));
        }
        for whole in self.formulas().filter(|&lit| self.is(lit).is_some()) {
            let parts = self.parts(whole).into_iter();
            found.extend(parts.map(|part| -part).filter(open));
        }
        let mut seen = BTreeSet::new();
        found.retain(|lit| seen.insert(lit.abs()));
        found
    }
}
