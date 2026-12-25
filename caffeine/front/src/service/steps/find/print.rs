//! Turn rows into lines of text, and remember which row a line came from.
use super::form::Forms;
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
        for row in rows {
            match row {
                Row::Assume { hidden: true, .. } => self.next += 1,
                Row::Blank => self.put(depth, String::new()),
                Row::Assume { form, .. } => {
                    self.put(depth, format!("assume {}", self.forms.show(*form)));
                }
                Row::Line(line) => self.put(depth, self.line(line)),
                Row::Case(arm) => {
                    self.next += 1;
                    self.case(arm, depth);
                }
                Row::Block(block) => {
                    self.next += 1;
                    let yes_no = matches!(&block.arms[..], [_, no] if no.word == Word::Else);
                    if block.gives.is_none() && block.shape == Shape::If
                        || yes_no && self.style.yes_no_as_if
                    {
                        self.two(block, depth);
                    } else if block.gives.is_some() {
                        self.list(block, depth);
                    } else {
                        self.apart(block, depth);
                    }
                }
            }
        }
    }

    /// The second half of `if A { .. } else { .. }`.
    pub fn other(&mut self, arm: &Arm) {
        self.next += 1;
        self.frame(0, "else {");
        self.print(&arm.rows, 1);
        self.frame(0, "}");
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

    fn list(&mut self, block: &Block, depth: usize) {
        self.frame(depth, "cases {");
        for arm in &block.arms {
            self.case(arm, depth + 1);
        }
        self.frame(depth, "}");
    }

    fn case(&mut self, arm: &Arm, depth: usize) {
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
        self.print(&arm.rows, depth + 1);
        self.frame(depth, "}");
    }
}
