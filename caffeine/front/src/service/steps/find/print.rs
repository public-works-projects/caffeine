//! Turn rows into lines of text, and remember which row a line came from.
use super::form::{F, Forms};
use super::page::{Arm, Block, Cite, Line, Row, Word};
use super::plan::Shape;
use super::style::Style;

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
    style: Style,
    next: usize,
}

impl<'p, 'a> Printer<'p, 'a> {
    pub fn new(forms: &'p Forms<'a>, style: Style) -> Self {
        Self {
            forms,
            lines: vec![],
            style,
            next: 0,
        }
    }

    pub fn cite(&self, cite: &Cite) -> String {
        match cite {
            Cite::Fact(f) => self.forms.show(*f),
            Cite::Rule(rule) => rule.reason.clone(),
            Cite::Clash(f) => format!("lnc({})", self.forms.show(*f)),
            Cite::Cases => "cases".to_owned(),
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

    fn line(&self, line: &Line) -> String {
        let reason = self.cite(&line.cites[line.pick]);
        format!("{} by {reason}", self.forms.show(line.form))
    }

    pub fn print(&mut self, rows: &[Row], depth: usize) {
        let mut rows = rows.iter();
        while let Some(row) = rows.next() {
            match row {
                Row::Assume { hidden: true, .. } => self.next += 1,
                Row::Blank => self.put(depth, String::new()),
                Row::Assume { form, .. } => {
                    self.put(depth, format!("assume {}", self.forms.show(*form)));
                }
                Row::Line(line) => self.put(depth, self.line(line)),
                Row::Case { arm, goal } => {
                    self.next += 1;
                    self.case(arm, *goal, depth);
                }
                Row::Block(block) => {
                    self.next += 1;
                    if block.claimed {
                        let head = rows.next().and_then(Row::line);
                        self.claimed(block, head.expect("a head"), depth);
                    } else if block.shape == Shape::If {
                        self.two(block, depth);
                    } else {
                        self.apart(block, depth);
                    }
                }
            }
        }
    }

    fn two(&mut self, block: &Block, depth: usize) {
        for (i, arm) in block.arms.iter().enumerate() {
            let head = match i {
                0 => format!("if {} {{", self.forms.show(arm.guard)),
                _ => "} else {".to_owned(),
            };
            self.frame(depth, head);
            self.print(&arm.rows, depth + 1);
        }
        self.frame(depth, "}");
    }

    fn apart(&mut self, block: &Block, depth: usize) {
        for arm in &block.arms {
            self.frame(depth, format!("if {} {{", self.forms.show(arm.guard)));
            self.print(&arm.rows, depth + 1);
            self.frame(depth, "}");
        }
    }

    /// The line after the block comes first here, as its head.
    fn claimed(&mut self, block: &Block, line: &Line, depth: usize) {
        let head = self.lines.len();
        self.frame(depth, format!("{} {{", self.line(line)));
        for arm in &block.arms {
            self.case(arm, line.form, depth + 1);
        }
        self.frame(depth, "}");
        self.lines[head].row = Some(self.next);
        self.next += 1;
    }

    fn case(&mut self, arm: &Arm, goal: F, depth: usize) {
        let guard = self.forms.show(arm.guard);
        let head = match arm.word {
            Word::Case | Word::Below => guard,
            Word::ElseCase => format!("else {guard}"),
            Word::Else => "else".to_owned(),
        };
        let width = self.style.one_line_case;
        match arm.rows.as_slice() {
            [] => return self.frame(depth, format!("{head} {{ }}")),
            [Row::Line(line)] => {
                let text = format!("{head} {{ {} }}", self.line(line));
                if text.chars().count() <= width {
                    return self.put(depth, text);
                }
            }
            _ => {}
        }
        self.frame(depth, format!("{head} {{"));
        match arm.rows.as_slice() {
            [first @ .., Row::Block(block), Row::Line(line)]
                if self.style.short_nested_cases
                    && block.claimed
                    && self.forms.same(line.form, goal) =>
            {
                self.print(first, depth + 1);
                self.next += 1;
                for arm in &block.arms {
                    self.case(arm, goal, depth + 1);
                }
                self.next += 1;
            }
            rows => self.print(rows, depth + 1),
        }
        self.frame(depth, "}");
    }
}
