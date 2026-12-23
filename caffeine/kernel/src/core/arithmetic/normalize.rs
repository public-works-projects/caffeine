use super::budget::{Budget, words};
use super::polynomial::Polynomial;
use super::{Failure, Result, invalid};
use crate::core::{Kind, Term};
use caffeine_limbs::{canonical, euclidean};
use caffeine_rational::Rational;
use num_bigint::{BigInt, Sign};

pub(super) const INT: &str = "Int";
pub(super) const REAL: &str = "Real";
pub(super) const EMBED: &str = "$mixed.real";
const MAX_DEPTH: usize = 128;
pub(super) const MAX_ATOMS: usize = 256;
pub(super) const MAX_ATOM_SIZE: usize = 2048;

pub(super) struct Normalizer<'work> {
    pub(super) work: &'work mut Budget,
    atoms: Vec<Term>,
}

#[derive(Clone, Copy)]
pub(super) enum RingOp {
    Add,
    Mul,
}

pub(super) enum IntegerTerm<'t> {
    Ring(RingOp, &'t Term, &'t Term),
    Constant(BigInt),
    FloorOfEmbed(&'t Term),
    Atom,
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
        match integer_term(term, depth, self.work)? {
            IntegerTerm::Ring(operation, a, b) => {
                let mut a = self.integer(a, depth + 1)?;
                let b = self.integer(b, depth + 1)?;
                match operation {
                    RingOp::Add => {
                        a.sum(b, self.work)?;
                        Ok(a)
                    }
                    RingOp::Mul => a.product(&b, self.work),
                }
            }
            IntegerTerm::Constant(value) => Ok(Polynomial::constant(value)),
            IntegerTerm::FloorOfEmbed(operand) => self.integer(operand, depth + 2),
            IntegerTerm::Atom => self.atom(term, depth),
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

pub(super) fn integer_term<'t>(
    term: &'t Term,
    depth: usize,
    work: &mut Budget,
) -> Result<IntegerTerm<'t>> {
    visit(depth, work)?;
    if term.sort() != INT {
        return Err(invalid("arithmetic requires integer operands"));
    }
    let Kind::App(name, args) = term.kind() else {
        return Ok(IntegerTerm::Atom);
    };
    if name == "$mixed.floor" {
        return floor_term(args, depth, work);
    }
    let Some(operation) = name.strip_prefix("$int.") else {
        return Ok(IntegerTerm::Atom);
    };
    match (operation, args.as_slice()) {
        ("add", [a, b]) => Ok(IntegerTerm::Ring(RingOp::Add, a, b)),
        ("mul", [a, b]) => Ok(IntegerTerm::Ring(RingOp::Mul, a, b)),
        // [SMTLIBInts27], Ints 2.7, div/mod definition and zero note.
        // Only separately checked working assigns numerical properties to
        // these terms, including when they appear below an embedding.
        ("div" | "mod" | "divTrunc" | "remTrunc" | "divFloor" | "modFloor", [n, d])
            if n.sort() == INT && d.sort() == INT =>
        {
            Ok(IntegerTerm::Atom)
        }
        (literal, []) => Ok(IntegerTerm::Constant(work.number(literal)?)),
        _ => Err(invalid("invalid integer operator rank")),
    }
}

pub(super) fn embed_operand(args: &[Term]) -> Result<&Term> {
    match args {
        [operand] if operand.sort() == INT => Ok(operand),
        _ => Err(invalid("embedding requires one Int operand")),
    }
}

// [SMTLIBRealsInts27], to_int floor interval. Mixed.FloorModel.floor_of_int
// proves the round trip. Only the exact embedded or literal forms reduce.
fn floor_term<'t>(args: &'t [Term], depth: usize, work: &mut Budget) -> Result<IntegerTerm<'t>> {
    let [source] = args else {
        return Err(invalid("floor requires one Real operand"));
    };
    if source.sort() != REAL {
        return Err(invalid("floor requires one Real operand"));
    }
    let Kind::App(name, args) = source.kind() else {
        return Ok(IntegerTerm::Atom);
    };
    if name == EMBED {
        visit(depth + 1, work)?;
        Ok(IntegerTerm::FloorOfEmbed(embed_operand(args)?))
    } else if let Some(value) = closed_real(source, depth + 1, work)? {
        rational_floor(&value, work).map(|(value, _)| IntegerTerm::Constant(value))
    } else {
        Ok(IntegerTerm::Atom)
    }
}

// MR-FLOOR / Mixed.FloorModel.floor_pair. The parsed denominator is
// positive, so E-06 yields the floor and whether the residual is nonzero.
pub(super) fn literal_floor(term: &Term, work: &mut Budget) -> Result<(BigInt, bool)> {
    let value = closed_real(term, 0, work)?
        .ok_or_else(|| invalid("expected an exact Real literal or closed divReal quotient"))?;
    rational_floor(&value, work)
}

// RR-DIV. Retain the closed-literal input fragment for the discrete rules.
// A divReal chain is exact only when every operand is itself in the fragment.
fn closed_real(term: &Term, depth: usize, work: &mut Budget) -> Result<Option<Rational>> {
    visit(depth, work)?;
    if term.sort() != REAL {
        return Err(invalid("expected a Real operand"));
    }
    let Kind::App(name, args) = term.kind() else {
        return Ok(None);
    };
    if let ("$real.div", [a, b]) = (name.as_str(), args.as_slice()) {
        let a = closed_real(a, depth + 1, work)?;
        let b = closed_real(b, depth + 1, work)?;
        return match (a, b) {
            (Some(a), Some(b)) => Ok(Some(a.div(&b, work.coefficients())?)),
            _ => Ok(None),
        };
    }
    if args.is_empty()
        && let Some(literal) = name.strip_prefix("$real.")
    {
        return Ok(Some(Rational::parse(literal, work.coefficients())?));
    }
    Ok(None)
}

fn rational_floor(value: &Rational, work: &mut Budget) -> Result<(BigInt, bool)> {
    let numerator = value.numerator();
    let denominator = value.denominator();
    let buffers = words(numerator) + words(denominator) + 2;
    work.cross(numerator, denominator)?;
    work.spend(3 * buffers)?;
    let (sign, mut q) = numerator.to_u32_digits();
    let (_, d) = denominator.to_u32_digits();
    let mut r = vec![0; d.len() + 1];
    let (negative, q_len, r_len) =
        euclidean::div_rem(&mut q, sign == Sign::Minus, &d, false, &mut r).ok_or(Failure::Limit)?;
    if q_len > q.len()
        || r_len > d.len()
        || canonical::canonical(&q, negative) != (negative, q_len)
        || canonical::canonical(&r, false).1 != r_len
    {
        return Err(Failure::Limit);
    }
    let sign = if negative { Sign::Minus } else { Sign::Plus };
    Ok((BigInt::from_slice(sign, &q[..q_len]), r_len != 0))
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
