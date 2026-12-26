#![forbid(unsafe_code)]
//! How an author divides a row does not matter. `A implies (B and C)` can stand
//! as one row, as `A implies B` and `A implies C`, or as the `and` of those two.
//! A line that cites another row gets the same answer in each case.
use caffeine_view::check_source;
use std::collections::BTreeSet;
use std::fmt;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Op {
    And,
    Or,
    Implies,
    Iff,
}
use Op::{And, Iff, Implies, Or};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Form {
    Atom(usize),
    Not(Rc<Form>),
    Two(Op, Rc<Form>, Rc<Form>),
}
use Form::{Atom, Not, Two};

impl fmt::Display for Form {
    fn fmt(&self, out: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Atom(at) => write!(out, "{}", ["A", "B", "C"][*at]),
            Not(body) => write!(out, "not {body}"),
            Two(op, a, b) => {
                let word = match op {
                    And => "and",
                    Or => "or",
                    Implies => "implies",
                    Iff => "iff",
                };
                write!(out, "({a} {word} {b})")
            }
        }
    }
}

fn not(body: &Form) -> Form {
    Not(Rc::new(body.clone()))
}

fn two(op: Op, a: &Form, b: &Form) -> Form {
    Two(op, Rc::new(a.clone()), Rc::new(b.clone()))
}

fn holds(form: &Form, row: usize) -> bool {
    match form {
        Atom(at) => row >> at & 1 == 1,
        Not(body) => !holds(body, row),
        Two(And, a, b) => holds(a, row) && holds(b, row),
        Two(Or, a, b) => holds(a, row) || holds(b, row),
        Two(Implies, a, b) => !holds(a, row) || holds(b, row),
        Two(Iff, a, b) => holds(a, row) == holds(b, row),
    }
}

fn entails<'a>(rows: impl IntoIterator<Item = &'a Form> + Clone, claim: &Form) -> bool {
    (0..8).all(|at| holds(claim, at) || !rows.clone().into_iter().all(|row| holds(row, at)))
}

/// Every formula whose atoms are `from..to` from left to right.
fn shapes(from: usize, to: usize) -> Vec<Form> {
    if from + 1 == to {
        return vec![Atom(from)];
    }
    let mut all = vec![];
    for split in from + 1..to {
        for op in [Implies, And, Or, Iff] {
            for a in shapes(from, split) {
                all.extend(shapes(split, to).iter().map(|b| two(op, &a, b)));
            }
        }
    }
    all
}

/// A condition holds neither `implies` nor `iff`.
fn readable(form: &Form, condition: bool) -> bool {
    match form {
        Two(Implies | Iff, ..) if condition => false,
        Two(op, a, b) => readable(a, condition || *op == Implies) && readable(b, condition),
        _ => true,
    }
}

/// The pairs of rows that say together what this one says.
fn cuts(form: &Form, condition: bool) -> Vec<(Form, Form)> {
    let (op, a, b) = match form {
        Atom(_) => return vec![],
        Not(body) => {
            let pairs = cuts(body, !condition).into_iter();
            return pairs.map(|(a, b)| (not(&a), not(&b))).collect();
        }
        Two(op, a, b) => (*op, &**a, &**b),
    };
    match (op, condition) {
        (And, false) | (Or, true) => vec![(a.clone(), b.clone())],
        (Iff, false) => vec![(two(Implies, a, b), two(Implies, b, a))],
        (Iff, true) => vec![(two(And, a, b), two(And, &not(a), &not(b)))],
        (Implies, true) => vec![],
        _ => {
            let left = cuts(a, condition || op == Implies).into_iter();
            let right = cuts(b, condition).into_iter();
            left.map(|(x, y)| (two(op, &x, b), two(op, &y, b)))
                .chain(right.map(|(x, y)| (two(op, a, &x), two(op, a, &y))))
                .collect()
        }
    }
}

/// The row itself first, then all ways to divide it, each also as one `and`.
fn divisions(root: &Form) -> Vec<Vec<Form>> {
    let mut found = vec![vec![root.clone()]];
    let mut at = 0;
    while at < found.len() {
        let rows = found[at].clone();
        for (i, row) in rows.iter().enumerate() {
            for (a, b) in cuts(row, false) {
                let next = [&rows[..i], &[a, b], &rows[i + 1..]].concat();
                if !found.contains(&next) {
                    found.push(next);
                }
            }
        }
        at += 1;
    }
    let joined = found[1..].iter().map(|rows| {
        let all = rows.iter().cloned().reduce(|a, b| two(And, &a, &b));
        vec![all.unwrap()]
    });
    let joined: Vec<_> = joined.collect();
    found.extend(joined);
    found
}

/// The parts of a row below its top, and the opposite of each.
fn parts(form: &Form, into: &mut BTreeSet<Form>) {
    let below: &[&Rc<Form>] = match form {
        Atom(_) => &[],
        Not(body) => &[body],
        Two(_, a, b) => &[a, b],
    };
    for part in below {
        into.extend([(***part).clone(), not(part)]);
        parts(part, into);
    }
}

fn accepted(rows: &[Form], given: &[&Form], claim: &Form, cite: &Form) -> bool {
    let rows: Vec<_> = rows.iter().chain(given.iter().copied()).collect();
    let mut src = "predicate A predicate B predicate C\n".to_owned();
    let mut lines = String::new();
    for (i, row) in rows.iter().enumerate() {
        src += &format!("postulate spec r{i} {{ {row} }}\n");
        lines += &format!("{row} by r{i}\n");
    }
    src += &format!("spec t {{ {claim} }}\nproof t {{\n{lines}{claim} by {cite}\ndone }}");
    let reply = check_source(&src, src.len());
    let reply: serde_json::Value = serde_json::from_str(&reply).unwrap();
    if reply["checked"] == false {
        // Only the last line may fail.
        let start = reply["error"]["span"]["start"].as_u64().unwrap() as usize;
        assert!(
            start > src.find(&lines).unwrap() + lines.len() - 2,
            "{src}\n{reply}"
        );
    }
    reply["checked"] == true
}

/// Ask for each claim that needs the root and all of the given rows.
fn compare(root: &Form, given: &[&Form], pool: &BTreeSet<Form>, seen: &mut (usize, usize)) {
    let all: Vec<_> = given.iter().copied().chain([root]).collect();
    if entails(all.iter().copied(), &two(And, &Atom(0), &not(&Atom(0)))) {
        return;
    }
    let forms = divisions(root);
    for claim in pool.iter().filter(|claim| !given.contains(claim)) {
        let without = |i: usize| all.iter().enumerate().filter(move |(j, _)| *j != i);
        let needed = |i: usize| !entails(without(i).map(|(_, row)| *row), claim);
        if !entails(all.iter().copied(), claim) || !(0..all.len()).all(needed) {
            continue;
        }
        for cite in given {
            let whole = accepted(&forms[0], given, claim, cite);
            for rows in &forms[1..] {
                let answer = accepted(rows, given, claim, cite);
                let rows: Vec<_> = rows.iter().map(Form::to_string).collect();
                assert_eq!(answer, whole, "{root}: {claim} by {cite} from {rows:?}");
                seen.0 += 1;
            }
            seen.1 += usize::from(whole);
        }
    }
}

#[test]
fn the_answer_does_not_depend_on_how_a_row_is_divided() {
    let mut seen = (0, 0);
    for root in [shapes(0, 2), shapes(0, 3)].concat() {
        if !readable(&root, false) || cuts(&root, false).is_empty() {
            continue;
        }
        let mut pool = BTreeSet::new();
        parts(&root, &mut pool);
        for one in &pool {
            compare(&root, &[one], &pool, &mut seen);
            for other in pool.range(one..).skip(1) {
                compare(&root, &[one, other], &pool, &mut seen);
            }
        }
    }
    assert!(seen.0 > 400 && seen.1 > 100, "{seen:?}");
}

// `A implies (B and C)` can be cited whole when only its two halves stand. An
// `iff` inside `implies` or `or` would need one more cut and cannot.
#[test]
fn a_divided_row_can_still_be_cited_whole() {
    for root in [shapes(0, 2), shapes(0, 3)].concat() {
        let deep = matches!(&root, Two(Implies | Or, a, b)
            if [a, b].iter().any(|side| matches!(***side, Two(Iff, ..))));
        if !readable(&root, false) {
            continue;
        }
        for (a, b) in cuts(&root, false) {
            let half = |row: &Form| accepted(std::slice::from_ref(row), &[], &root, &root);
            assert!(!half(&a) && !half(&b), "{root}");
            assert_eq!(accepted(&[a, b], &[], &root, &root), !deep, "{root}");
        }
    }
}
