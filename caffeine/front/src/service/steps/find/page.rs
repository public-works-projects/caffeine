//! Lines and blocks of a found proof, before they become text.
use super::form::{F, FALSE, Forms, Node};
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
    /// The block that the line heads.
    Cases,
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
    /// The line after it is its head, `F by cases {`.
    pub claimed: bool,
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
}

/// Visit every row, blocks before their arms.
pub(super) fn walk<'r>(rows: &'r [Row], visit: &mut impl FnMut(&'r Row)) {
    for row in rows {
        visit(row);
        if let Row::Block(block) = row {
            for arm in &block.arms {
                walk(&arm.rows, visit);
            }
        }
    }
}

/// Take the lines that only state a rule out of the rows. They rest on
/// nothing, so they may come anywhere above their use.
pub(super) fn rules_of(rows: &mut Vec<Row>, inside: bool, rules: &mut Vec<Row>) {
    let stated = |row: &Row| row.line().is_some_and(Line::is_rule);
    let mut dropped = false;
    for mut row in std::mem::take(rows) {
        if std::mem::take(&mut dropped)
            && let Row::Line(line) = &mut row
        {
            line.cites.retain(|cite| !matches!(cite, Cite::Cases));
        }
        if stated(&row) {
            rules.push(row);
            continue;
        }
        if let Row::Block(block) = &mut row
            && inside
        {
            for arm in &mut block.arms {
                rules_of(&mut arm.rows, inside, rules);
            }
            // A rule that was all of an arm already gives that case.
            let filled = |arm: &Arm| !arm.rows.is_empty();
            dropped = !block.arms.iter().any(filled);
            if dropped {
                continue;
            }
            if !block.claimed {
                block.arms.retain(filled);
            }
        }
        rows.push(row);
    }
}

/// The row with this number in the order of `walk`.
pub(super) fn find<'r>(rows: &'r mut [Row], number: &mut usize) -> Option<&'r mut Row> {
    for row in rows {
        if *number == 0 {
            return Some(row);
        }
        *number -= 1;
        if let Row::Block(block) = row {
            for arm in &mut block.arms {
                if let Some(row) = find(&mut arm.rows, number) {
                    return Some(row);
                }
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
        let Row::Block(block) = row else { continue };
        for arm in &mut block.arms {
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
            Row::Blank => 0.0,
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
                    Shape::Cases => 0.0,
                    _ => price::UNANNOUNCED,
                };
                let arms = block.arms.iter().map(|arm| {
                    price::GUARD_ATOM * atoms(arm.guard) + self::price(forms, &arm.rows, depth + 1)
                });
                price::BLOCK + split + depth as f64 + arms.sum::<f64>()
            }
        };
    }
    sum
}
