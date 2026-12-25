//! Lines and blocks of a found proof, before they become text.
use super::form::{F, FALSE, Forms, Node};
use super::key::Key;
use super::link::Instance;
use super::plan::Shape;
use super::style::price;
use std::rc::Rc;

/// What may follow `by`. A line keeps several in the order of taste. The
/// next one is tried when the checker does not take the first.
#[derive(Clone)]
pub(super) enum Cite {
    Fact(F),
    Rule(Rc<Instance>),
    /// `lnc(X)`
    Clash(F),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    /// States a rule's instance, and that alone.
    Rule,
    /// The same rule turned round.
    Turned,
    Forwards,
    Backwards,
    Narrowed,
    /// `clear`: the cases are plainly complete.
    Cover {
        clear: bool,
    },
    Refuted,
    Equal,
    Goal,
    /// Follows a block and says what all its arms gave.
    Close,
}

#[derive(Clone)]
pub(super) struct Line {
    pub form: F,
    pub cites: Vec<Cite>,
    pub pick: usize,
    pub kind: Kind,
    /// The facts it rests on, for the reply.
    pub from: Vec<F>,
}

#[derive(Clone)]
pub(super) struct Block {
    pub shape: Shape,
    pub arms: Vec<Arm>,
    /// What all its arms say, where that holds after it.
    pub gives: Option<F>,
}

#[derive(Clone)]
pub(super) struct Arm {
    pub guard: F,
    pub word: Word,
    pub rows: Vec<Row>,
}

/// How a case is headed.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Word {
    /// `A {`
    Case,
    /// `A {`, or `else A {` where the checker finds that a line in the
    /// case needs the denial of the cases above.
    Below,
    /// `Cons(x, r) {`, one more form for a `match` of the page.
    Form,
    /// `else A {`
    ElseCase,
    /// `else {`, where the guard is the denial of all cases above.
    Else,
}

#[derive(Clone)]
pub(super) enum Row {
    /// Opens a goal or names a case. A refused one is hidden.
    Assume {
        form: F,
        hidden: bool,
    },
    Line(Line),
    Block(Block),
    /// One more case for a block of the author's.
    Case(Arm),
    Blank,
}

impl Line {
    pub fn new(form: F, cites: Vec<Cite>, kind: Kind) -> Self {
        Self {
            form,
            cites,
            pick: 0,
            kind,
            from: vec![],
        }
    }

    /// Whether it only states a rule.
    pub fn is_rule(&self) -> bool {
        matches!(self.kind, Kind::Rule | Kind::Turned)
    }
}

impl Row {
    pub fn line(&self) -> Option<&Line> {
        match self {
            Row::Line(line) => Some(line),
            _ => None,
        }
    }

    /// What holds from here on.
    pub fn says(&self) -> Option<F> {
        match self {
            Row::Block(block) => block.gives,
            row => row.line().map(|line| line.form),
        }
    }

    fn arms(&self) -> &[Arm] {
        match self {
            Row::Block(block) => &block.arms,
            Row::Case(arm) => std::slice::from_ref(arm),
            _ => &[],
        }
    }

    fn arms_mut(&mut self) -> &mut [Arm] {
        match self {
            Row::Block(block) => &mut block.arms,
            Row::Case(arm) => std::slice::from_mut(arm),
            _ => &mut [],
        }
    }
}

/// Whether an arm holds cases for this goal and nothing else.
pub(super) fn only_cases(forms: &Forms, arm: &Arm, goal: F) -> bool {
    match arm.rows.as_slice() {
        [Row::Block(block)] if !matches!(block.shape, Shape::Match(_)) => {
            block.gives.is_some_and(|gives| forms.same(gives, goal))
        }
        _ => false,
    }
}

/// An `else`, or in place of one that only holds cases those cases. They
/// then stand below the ones that the `else` denied.
pub(super) fn raised(forms: &Forms, mut arm: Arm, goal: F) -> Vec<Arm> {
    if !only_cases(forms, &arm, goal) {
        return vec![arm];
    }
    let Some(Row::Block(inner)) = arm.rows.pop() else {
        unreachable!("the cases come first")
    };
    let below = |arm: Arm| Arm {
        word: match arm.word {
            Word::Case => Word::Below,
            word => word,
        },
        ..arm
    };
    inner.arms.into_iter().map(below).collect()
}

/// Visit every row, blocks before their arms.
pub(super) fn walk<'r>(rows: &'r [Row], visit: &mut impl FnMut(&'r Row)) {
    for row in rows {
        visit(row);
        for arm in row.arms() {
            walk(&arm.rows, visit);
        }
    }
}

/// Take the lines that only state a rule out of the rows. They rest on
/// nothing, so they may come anywhere above their use.
pub(super) fn rules_of(rows: &mut Vec<Row>, inside: bool, rules: &mut Vec<Row>) {
    take_rules(rows, inside, None, rules);
}

/// What each line and each list of cases rests on, in their order.
pub(super) fn uses(forms: &Forms, rows: &[Row]) -> Vec<Vec<Key>> {
    let mut used = vec![];
    walk(rows, &mut |row| {
        let facts: Vec<F> = match row {
            Row::Line(line) => {
                let cited = line.cites.iter().map(|cite| match cite {
                    Cite::Fact(f) | Cite::Clash(f) => *f,
                    Cite::Rule(rule) => rule.form,
                });
                cited.chain(line.from.iter().copied()).collect()
            }
            Row::Block(block) => {
                let guards: Vec<_> = block.arms.iter().map(|arm| arm.guard).collect();
                vec![forms.any(&guards)]
            }
            _ => vec![],
        };
        let parts = facts.iter().flat_map(|&f| forms.parts(f).to_vec());
        let all = facts.iter().copied().chain(parts);
        used.push(all.map(|f| forms.key(f)).collect());
    });
    used
}

/// `keep` is what the case has to say itself.
fn take_rules(rows: &mut Vec<Row>, inside: bool, keep: Option<F>, rules: &mut Vec<Row>) {
    let stated = |row: &Row| {
        let line = row.line().filter(|line| Some(line.form) != keep);
        line.is_some_and(|line| line.is_rule() && line.from.is_empty())
    };
    for mut row in std::mem::take(rows) {
        if stated(&row) {
            rules.push(row);
            continue;
        }
        if let Row::Block(block) = &mut row
            && inside
        {
            for arm in &mut block.arms {
                take_rules(&mut arm.rows, inside, block.gives, rules);
            }
            // A rule that was all of an arm already gives that case.
            block.arms.retain(|arm| !arm.rows.is_empty());
            if block.arms.is_empty() {
                continue;
            }
        }
        rows.push(row);
    }
}

/// Whether two cases say the same, line for line.
fn says_same(a: &[Row], b: &[Row]) -> bool {
    let same = |(a, b): (&Row, &Row)| {
        let (inner, other) = (a.arms(), b.arms());
        let mut arms = inner.iter().zip(other);
        a.says() == b.says()
            && inner.len() == other.len()
            && arms.all(|(a, b)| says_same(&a.rows, &b.rows))
    };
    a.len() == b.len() && a.iter().zip(b).all(same)
}

/// Put the first case of the i-th `match` whose cases say the same in its
/// place.
pub(super) fn open_single(rows: &mut Vec<Row>, i: &mut usize) -> bool {
    for at in 0..rows.len() {
        if let Row::Block(block) = &mut rows[at]
            && let (Shape::Match(_), [arm, others @ ..]) = (block.shape, &mut block.arms[..])
            && others.iter().all(|other| says_same(&arm.rows, &other.rows))
        {
            if *i == 0 {
                let inner = std::mem::take(&mut arm.rows);
                rows.splice(at..=at, inner);
                return true;
            }
            *i -= 1;
        }
        let mut arms = rows[at].arms_mut().iter_mut();
        if arms.any(|arm| open_single(&mut arm.rows, i)) {
            return true;
        }
    }
    false
}

/// The row with this number in the order of `walk`.
pub(super) fn find<'r>(rows: &'r mut [Row], number: &mut usize) -> Option<&'r mut Row> {
    for row in rows {
        if *number == 0 {
            return Some(row);
        }
        *number -= 1;
        for arm in row.arms_mut() {
            if let Some(row) = find(&mut arm.rows, number) {
                return Some(row);
            }
        }
    }
    None
}

/// Let the innermost case around this row deny the cases above it, if one
/// can. `None` when the row is not here. Numbers are those of `find`.
pub(super) fn deny_above(rows: &mut [Row], number: &mut usize) -> Option<bool> {
    for row in rows {
        if *number == 0 {
            return Some(false);
        }
        *number -= 1;
        for arm in row.arms_mut() {
            let denied = deny_above(&mut arm.rows, number);
            if denied == Some(false) && arm.word == Word::Below {
                arm.word = Word::ElseCase;
                return Some(true);
            }
            if denied.is_some() {
                return denied;
            }
        }
    }
    None
}

/// What a reader pays for these rows.
pub(super) fn price(forms: &Forms, rows: &[Row], depth: usize) -> f64 {
    let atoms = |f| forms.atoms(f).len() as f64;
    let mut sum = 0.0;
    for row in rows {
        sum += match row {
            // No search weighs a case that the author left out.
            Row::Blank | Row::Case(_) => 0.0,
            Row::Assume { form, .. } => price::LINE + price::ATOM * atoms(*form),
            Row::Line(line) => {
                let extra = match line.kind {
                    Kind::Backwards | Kind::Refuted => price::INDIRECT,
                    Kind::Cover { clear } => {
                        let cases = match (&line.cites[0], clear) {
                            (Cite::Fact(f), _) => {
                                forms.within(*f).into_iter().map(|f| match forms.node(f) {
                                    Node::Or(sides) => sides.len() - 1,
                                    _ => 0,
                                })
                            }
                            _ => unreachable!("a cover cites its cases"),
                        };
                        let cases = 1 + cases.sum::<usize>();
                        price::CASE * cases as f64 + if clear { 0.0 } else { price::UNCLEAR_CASES }
                    }
                    _ => 0.0,
                };
                let hard = if line.form == FALSE {
                    price::FALSE
                } else {
                    0.0
                };
                price::LINE + price::ATOM * atoms(line.form) + hard + extra
            }
            Row::Block(block) => {
                let split = match block.shape {
                    Shape::Cases | Shape::Match(_) => 0.0,
                    Shape::If => price::UNANNOUNCED,
                };
                let arms = block.arms.iter().map(|arm| {
                    price::GUARD_ATOM * atoms(arm.guard) + self::price(forms, &arm.rows, depth + 1)
                });
                let gives = block.gives.map_or(0.0, |_| price::LINE);
                price::BLOCK + split + gives + depth as f64 + arms.sum::<f64>()
            }
        };
    }
    sum
}
