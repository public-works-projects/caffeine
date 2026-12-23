use super::budget::Budget;
use super::polynomial::Polynomial;
use super::{Failure, Result, invalid};
use crate::core::{Kind, Term};

pub(super) const INT: &str = "Int";
const MAX_DEPTH: usize = 128;
pub(super) const MAX_ATOMS: usize = 256;
pub(super) const MAX_ATOM_SIZE: usize = 2048;

pub(super) struct Normalizer<'work> {
    pub(super) work: &'work mut Budget,
    atoms: Vec<Term>,
}

impl<'work> Normalizer<'work> {
    pub(super) fn new(work: &'work mut Budget) -> Self {
        Self {
            atoms: Vec::new(),
            work,
        }
    }

    pub(super) fn atom_count(&self) -> usize {
        self.atoms.len()
    }

    pub(super) fn truncate_atoms(&mut self, count: usize) {
        self.atoms.truncate(count);
    }

    // R-ARITH-01 / AR-NORM follows the reflection invariant of
    // [GregoireMahboubi2005], Grégoire and
    // Mahboubi, TPHOLs 2005, §3.2. Our sparse coefficient representation
    // denotes the same integer as the typed expression under any valuation.
    pub(super) fn integer(&mut self, term: &Term, depth: usize) -> Result<Polynomial> {
        visit(depth, self.work)?;
        if term.sort() != INT {
            return Err(invalid("arithmetic requires integer operands"));
        }
        let Kind::App(name, args) = term.kind() else {
            return self.atom(term, depth);
        };
        let Some(operation) = name.strip_prefix("$int.") else {
            return self.atom(term, depth);
        };
        match (operation, args.as_slice()) {
            ("add" | "mul", [a, b]) => {
                let mut a = self.integer(a, depth + 1)?;
                let b = self.integer(b, depth + 1)?;
                if operation == "add" {
                    a.sum(b, self.work)?;
                    Ok(a)
                } else {
                    a.product(&b, self.work)
                }
            }
            // [SMTLIBInts27], Tinelli, Ints 2.7, div/mod definition and zero
            // note. For all conventions, R-ARITH-06/06b admits numerical
            // properties only through separately checked working.
            ("div" | "mod" | "divTrunc" | "remTrunc" | "divFloor" | "modFloor", [n, d])
                if n.sort() == INT && d.sort() == INT =>
            {
                self.atom(term, depth)
            }
            (literal, []) => Ok(Polynomial::constant(self.work.number(literal)?)),
            _ => Err(invalid("invalid integer operator rank")),
        }
    }

    fn atom(&mut self, term: &Term, depth: usize) -> Result<Polynomial> {
        self.atom_id(term, depth).map(Polynomial::atom)
    }

    pub(super) fn atom_id(&mut self, term: &Term, depth: usize) -> Result<usize> {
        let mut available = MAX_ATOM_SIZE;
        measure(term, depth, &mut available, self.work)?;
        let size = MAX_ATOM_SIZE - available;
        // These are exact typed Core terms, including the kind, sort, and
        // children. Bound variables and embedded quantifiers are rejected.
        for (id, known) in self.atoms.iter().enumerate() {
            self.work.spend(size)?;
            if known == term {
                return Ok(id);
            }
        }
        let id = self.atoms.len();
        if id >= MAX_ATOMS {
            return Err(Failure::Limit);
        }
        self.atoms.push(term.clone());
        Ok(id)
    }
}

pub(super) fn visit(depth: usize, work: &mut Budget) -> Result<()> {
    if depth >= MAX_DEPTH {
        return Err(Failure::Limit);
    }
    work.spend(1)
}

pub(super) fn measure(
    term: &Term,
    depth: usize,
    available: &mut usize,
    work: &mut Budget,
) -> Result<()> {
    visit(depth, work)?;
    let symbol = match term.kind() {
        Kind::Local(name) | Kind::App(name, _) => name.len(),
        _ => 0,
    };
    let size = 1 + term.sort().len().div_ceil(32) + symbol.div_ceil(32);
    *available = available.checked_sub(size).ok_or(Failure::Limit)?;
    work.spend(size)?;
    match term.kind() {
        Kind::Bound(_) | Kind::Forall(..) => Err(invalid("arithmetic requires a ground term")),
        Kind::App(_, args) => {
            for arg in args {
                measure(arg, depth + 1, available, work)?;
            }
            Ok(())
        }
        Kind::Eq(a, b) | Kind::Or(a, b) | Kind::Imp(a, b) => {
            measure(a, depth + 1, available, work)?;
            measure(b, depth + 1, available, work)
        }
        Kind::Local(_) | Kind::False => Ok(()),
    }
}
