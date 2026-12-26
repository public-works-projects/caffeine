//! [CruzFilipeEtAl2017] §3. A checked program as a record that a small
//! separate program can replay without search. Each accepted row becomes one
//! record row. Its steps are found again from the evidence stored with that
//! row alone, so a record also shows that the stated evidence is enough.
//! Nothing here runs unless a record is asked for. The paper proves a checker
//! of clauses right. Places, rules and equality are ours, and not covered.
mod equal;
mod refute;
mod things;
use crate::View;
use caffeine_language::syntax::{Formula, Parameter, Term};
use caffeine_proofs::program::Program;
use caffeine_proofs::replay::{Origin, Proof};
use refute::{Known, Refute};
use std::collections::BTreeMap;
use std::fmt::Write;
use things::{Env, Lit, Things};

type Outcome<T> = Result<T, String>;

impl View<'_, '_> {
    /// The record of a fully checked program.
    pub fn record(&self, source: &str) -> Outcome<String> {
        if self.book.defines() || self.book.signature.numbers {
            return Err(format!(
                "This file {}. The second checker does not know that yet, so there is no \
                 record of it.",
                self.book.beyond()
            ));
        }
        let mut out = String::new();
        for declared in &self.declarations {
            self.declare(declared, &mut out);
        }
        for proof in &self.proofs {
            let line = |at: usize| 1 + source[..at].matches('\n').count();
            let mut writer = Writer::new(self.0, proof);
            writer
                .rows(&line)
                .and_then(|()| writer.close())
                .map_err(|why| format!("proof {}: {why}", proof.name))?;
            out += &writer.out;
        }
        Ok(out)
    }

    fn declare(&self, (kind, name): &(&str, &str), out: &mut String) {
        *out += &format!("{kind} {name}");
        if *kind == "spec" {
            let spec = &self.book.specs[name];
            for Parameter { name, sort, .. } in &spec.params {
                *out += &format!(" ({name} {sort})");
            }
            *out += " : ";
            written(&spec.statement, out);
        } else if let Some(rank) = self.book.signature.symbols.get(name)
            && *kind != "post"
        {
            for sort in &rank.inputs {
                *out += &format!(" {sort}");
            }
            if let Some(sort) = &rank.output {
                *out += &format!(" -> {sort}");
            }
        }
        out.push('\n');
    }
}

// A formula as its author grouped it, operator first.
fn written(formula: &Formula, out: &mut String) {
    let mut group = |name: &str, parts: &[&Formula]| {
        *out += &format!("({name}");
        for part in parts {
            out.push(' ');
            written(part, out);
        }
        out.push(')');
    };
    match formula {
        Formula::Atomic(caffeine_language::syntax::Atom::Predicate(atom)) => term(atom, out),
        Formula::Atomic(
            caffeine_language::syntax::Atom::Equal(left, right)
            | caffeine_language::syntax::Atom::Is(left, right),
        ) => {
            *out += "(= ";
            term(left, out);
            out.push(' ');
            term(right, out);
            out.push(')');
        }
        Formula::False => group("or", &[]),
        Formula::Not(inner) => group("not", &[inner]),
        Formula::And(parts) => group("and", &parts.iter().collect::<Vec<_>>()),
        Formula::Or(parts) => group("or", &parts.iter().collect::<Vec<_>>()),
        Formula::Implies(head, tail) => group("implies", &[head, tail]),
        Formula::Iff(left, right) => group("iff", &[left, right]),
    }
}

fn term(term: &Term, out: &mut String) {
    let args = term.args.as_deref().unwrap_or_default();
    if args.is_empty() {
        *out += term.name.text();
        return;
    }
    *out += &format!("({}", term.name);
    for arg in args {
        out.push(' ');
        self::term(arg, out);
    }
    out.push(')');
}

struct Writer<'p, 'a> {
    program: &'p Program<'a>,
    proof: &'p Proof<'a>,
    things: Things<'a>,
    env: Env<'a>,
    // What each finished row says, and the row of each fact.
    rows: Vec<(Lit, Lit)>,
    of_fact: Vec<usize>,
    out: String,
}

impl<'p, 'a> Writer<'p, 'a> {
    fn new(program: &'p Program<'a>, proof: &'p Proof<'a>) -> Self {
        let params = &program.book.specs[proof.name].params;
        let mut things = Things::default();
        let env = params
            .iter()
            .map(|p| (p.name, things.parameter()))
            .collect();
        Self {
            program,
            proof,
            things,
            env,
            rows: vec![],
            of_fact: vec![],
            out: format!("proof {}\n", proof.name),
        }
    }

    // The `and` of some suppositions, from outside inwards. Zero is none.
    fn under(&mut self, suppositions: &[usize]) -> Lit {
        let mut place = 0;
        for &row in suppositions {
            let next = self
                .things
                .formula(&self.proof.facts[row].formula, &self.env);
            place = match place {
                0 => next,
                outer => self.things.and(vec![outer, next]),
            };
        }
        place
    }

    fn rows(&mut self, line: &impl Fn(usize) -> usize) -> Outcome<()> {
        for (id, fact) in self.proof.facts.iter().enumerate() {
            let claim = self.things.formula(&fact.formula, &self.env);
            let mut known = vec![];
            known.extend(self.instance(id)?);
            let used = fact.sources();
            let used: Vec<_> = used.into_iter().map(|id| self.of_fact[id]).collect();
            let line = line(fact.span.start);
            // A row in a block can hold with fewer suppositions than it is
            // written under. Its support names those it needs.
            let place = self.under(&fact.support);
            let row = self.row(place, claim, known, &used);
            let row = row.map_err(|why| format!("line {line}, `{}`: {why}", fact.formula))?;
            self.of_fact.push(row);
        }
        Ok(())
    }

    // The rule named on a line, or on the line that `unrestrict` moves.
    fn instance(&mut self, id: usize) -> Outcome<Option<Known>> {
        let fact = &self.proof.facts[id];
        let rule = match &fact.origin {
            Origin::Application { reason, .. } => Some(reason),
            _ => self.proof.lifted_rule(fact),
        };
        let Some(rule) = rule else {
            return Ok(None);
        };
        let spec = &self.program.book.specs[rule.name.text()];
        let args = rule.args.as_deref().unwrap_or_default();
        let args: Vec<_> = args
            .iter()
            .map(|arg| self.things.term(arg, &self.env))
            .collect();
        let names = spec.params.iter().map(|p| p.name);
        let env: BTreeMap<_, _> = names.zip(args.iter().copied()).collect();
        let lit = self.things.formula(&spec.statement, &env);
        let mut text = format!("inst {lit} {}", rule.name);
        for arg in args {
            write!(text, " {arg}").expect("a string");
        }
        Ok(Some((lit, text)))
    }

    fn row(&mut self, place: Lit, claim: Lit, known: Vec<Known>, used: &[usize]) -> Outcome<usize> {
        let rows = used.iter().map(|&row| (row, self.rows[row - 1]));
        let rows = rows.collect();
        let steps = Refute::new(&mut self.things, rows).prove(place, claim, known)?;
        self.out += &std::mem::take(&mut self.things.new);
        self.out += &format!("row {place} {claim}\n");
        for step in steps {
            self.out += &step;
            self.out.push('\n');
        }
        self.rows.push((place, claim));
        Ok(self.rows.len())
    }

    // The row that already says this, or a new one.
    fn shown(&mut self, place: Lit, claim: Lit, used: &[usize]) -> Outcome<usize> {
        match self.rows.iter().position(|row| *row == (place, claim)) {
            Some(at) => Ok(at + 1),
            None => self.row(place, claim, vec![], used),
        }
    }

    // One row for each goal still open, then the statement itself.
    fn close(&mut self) -> Outcome<()> {
        let mut met = vec![];
        for (scope, formula, facts) in self.proof.met_goals()? {
            let claim = self.things.formula(formula, &self.env);
            let used: Vec<_> = facts.into_iter().map(|id| self.of_fact[id]).collect();
            let place = self.under(&self.proof.suppositions(scope));
            let row = self.shown(place, claim, &used);
            met.push(row.map_err(|why| format!("goal `{formula}`: {why}"))?);
        }
        let statement = &self.program.book.specs[self.proof.name].statement;
        let claim = self.things.formula(statement, &self.env);
        let last = self.shown(0, claim, &met);
        let last = last.map_err(|why| format!("close: {why}"))?;
        self.out += &format!("end {last}\n");
        Ok(())
    }
}
