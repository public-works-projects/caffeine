//! Lines and blocks of a found proof, before they become text.
use super::form::{F, FALSE, Forms, Node};
use super::link::Instance;
use super::plan::Shape;
use super::style::{Several, Style, price};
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
    pub arms: Vec<(F, Vec<Row>)>,
    /// The cases, when none is impossible.
    pub cases: Option<Vec<F>>,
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
            for (_, rows) in &block.arms {
                walk(rows, visit);
            }
        }
    }
}

/// Take the lines that only state a rule out of the rows. They rest on
/// nothing, so they may come anywhere above their use.
pub(super) fn rules_of(rows: &mut Vec<Row>, inside: bool, rules: &mut Vec<Row>) {
    let stated = |row: &Row| row.line().is_some_and(Line::is_rule);
    for mut row in std::mem::take(rows) {
        if stated(&row) {
            rules.push(row);
            continue;
        }
        if let Row::Block(block) = &mut row
            && inside
        {
            for (_, rows) in &mut block.arms {
                rules_of(rows, inside, rules);
            }
            // A rule that was all of an arm already gives that case.
            block.arms.retain(|(_, rows)| !rows.is_empty());
            if block.arms.is_empty() {
                continue;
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
            for (_, rows) in &mut block.arms {
                if let Some(row) = find(rows, number) {
                    return Some(row);
                }
            }
        }
    }
    None
}

/// One written line. `row` is its number in the order of `walk`. The
/// lines that only hold a block together have none.
pub(super) struct Text {
    pub depth: usize,
    pub text: String,
    pub row: Option<usize>,
}

impl Text {
    pub fn frame(depth: usize, text: impl Into<String>) -> Self {
        let text = text.into();
        let row = None;
        Self { depth, text, row }
    }
}

pub(super) struct Printer<'p, 'a> {
    pub forms: &'p Forms<'a>,
    pub lines: Vec<Text>,
    several: Several,
    next: usize,
}

impl<'p, 'a> Printer<'p, 'a> {
    pub fn new(forms: &'p Forms<'a>, style: Style) -> Self {
        Self {
            forms,
            lines: vec![],
            several: style.several,
            next: 0,
        }
    }

    pub fn cite(&self, cite: &Cite) -> String {
        match cite {
            Cite::Fact(f) => self.forms.show(*f),
            Cite::Rule(rule) => rule.reason.clone(),
            Cite::Clash(f) => format!("lnc({})", self.forms.show(*f)),
        }
    }

    fn put(&mut self, depth: usize, text: String) {
        let row = Some(self.next);
        self.next += 1;
        self.lines.push(Text { depth, text, row });
    }

    fn frame(&mut self, depth: usize, text: impl Into<String>) {
        self.lines.push(Text::frame(depth, text));
    }

    pub fn print(&mut self, rows: &[Row], depth: usize) {
        let mut rows = rows.iter().peekable();
        while let Some(row) = rows.next() {
            match row {
                Row::Assume { hidden: true, .. } => self.next += 1,
                Row::Blank => self.put(depth, String::new()),
                Row::Assume { form, .. } => {
                    self.put(depth, format!("assume {}", self.forms.show(*form)));
                }
                Row::Line(line) => {
                    let reason = self.cite(&line.cites[line.pick]);
                    let text = format!("{} by {reason}", self.forms.show(line.form));
                    self.put(depth, text);
                }
                Row::Block(block) => {
                    self.next += 1;
                    if block.shape == Shape::If {
                        self.two(block, depth);
                    } else if self.several == Several::Apart {
                        self.apart(block, depth);
                    } else if let Some(Row::Line(close)) = rows.next() {
                        self.claimed(block, close, depth);
                    }
                }
            }
        }
    }

    fn two(&mut self, block: &Block, depth: usize) {
        for (i, (guard, rows)) in block.arms.iter().enumerate() {
            let head = match i {
                0 => format!("if {} {{", self.forms.show(*guard)),
                _ => "} else {".to_owned(),
            };
            self.frame(depth, head);
            self.print(rows, depth + 1);
        }
        self.frame(depth, "}");
    }

    fn apart(&mut self, block: &Block, depth: usize) {
        for (guard, rows) in &block.arms {
            self.frame(depth, format!("if {} {{", self.forms.show(*guard)));
            self.print(rows, depth + 1);
            self.frame(depth, "}");
        }
    }

    /// The closing line comes first here, as the head of the block. In a
    /// ladder each case denies the ones above it, which `else` says.
    fn claimed(&mut self, block: &Block, close: &Line, depth: usize) {
        let head = self.lines.len();
        self.frame(
            depth,
            format!("{} by cases {{", self.forms.show(close.form)),
        );
        let last = block.arms.len() - 1;
        for (i, (guard, rows)) in block.arms.iter().enumerate() {
            let guard = self.forms.show(*guard);
            let head = match (block.shape, i) {
                (Shape::Ladder, i) if i == last => "else {".to_owned(),
                (Shape::Ladder, 1..) => format!("else {guard} {{"),
                _ => format!("{guard} {{"),
            };
            self.frame(depth + 1, head);
            self.print(rows, depth + 2);
            self.frame(depth + 1, "}");
        }
        self.frame(depth, "}");
        self.lines[head].row = Some(self.next);
        self.next += 1;
    }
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
                let arms = block.arms.iter().map(|(guard, rows)| {
                    price::GUARD_ATOM * atoms(*guard) + self::price(forms, rows, depth + 1)
                });
                price::BLOCK + split + depth as f64 + arms.sum::<f64>()
            }
        };
    }
    sum
}
