//! One edit of the submitted text that holds all new lines. The words of
//! the page between two gaps stay as they are.
use super::form::Forms;
use super::gaps::Gap;
use super::print::{Printer, Text};
use super::style::Style;
use std::ops::Range;

/// A written line, and the row it came from.
pub(super) struct Placed {
    pub gap: usize,
    pub line: Text,
    /// Its bytes in the edited document.
    pub span: Range<usize>,
}

pub(super) struct Edit {
    pub start: usize,
    pub end: usize,
    pub text: String,
    pub placed: Vec<Placed>,
}

const INDENT: &str = "    ";

pub(super) struct Layout<'l, 'a> {
    pub source: &'l str,
    pub forms: &'l Forms<'a>,
    pub style: Style,
    pub needs_close: bool,
}

impl Layout<'_, '_> {
    /// `gaps` come in the order of the text.
    pub fn edit(&self, gaps: &[Gap]) -> Edit {
        let mut edit: Option<Edit> = None;
        for (i, gap) in gaps.iter().enumerate() {
            let mut printer = Printer::new(self.forms, self.style);
            printer.print(&gap.rows, 0);
            let mut lines = printer.lines;
            if self.needs_close && i + 1 == gaps.len() {
                lines.push(Text::frame(0, "close"));
            }
            if lines.is_empty() {
                continue;
            }
            let start = gap.end;
            let edit = edit.get_or_insert_with(|| Edit {
                start,
                end: start,
                text: String::new(),
                placed: vec![],
            });
            edit.text += &self.source[edit.end..start];
            edit.end = gap.end;
            self.fill(edit, i, lines);
        }
        edit.unwrap_or(Edit {
            start: 0,
            end: 0,
            text: String::new(),
            placed: vec![],
        })
    }

    fn left(&self, at: usize) -> &str {
        let left = self.source[..at].rsplit(['\r', '\n']).next();
        left.expect("the text before a byte")
    }

    fn fill(&self, edit: &mut Edit, gap: usize, lines: Vec<Text>) {
        let newline = match self.source.contains("\r\n") {
            true => "\r\n",
            false => "\n",
        };
        let left = self.left(edit.end);
        let base = &left[..left.len() - left.trim_start().len()];
        let inside = self.source[edit.end..].starts_with('}');
        if !left.trim().is_empty() {
            edit.text += newline;
            edit.text += base;
        }
        for line in lines {
            if line.text.is_empty() {
                let kept = edit.text.trim_end_matches([' ', '\t']).len();
                edit.text.truncate(kept);
                edit.text += newline;
                edit.text += base;
                continue;
            }
            if inside {
                edit.text += INDENT;
            }
            edit.text += &INDENT.repeat(line.depth);
            let start = edit.start + edit.text.len();
            edit.text += &line.text;
            let span = start..edit.start + edit.text.len();
            edit.text += newline;
            edit.text += base;
            edit.placed.push(Placed { gap, line, span });
        }
        // After the brace of an `if` the rest of its line is still there.
        if self.source[edit.end..].starts_with(['\r', '\n']) {
            edit.text
                .truncate(edit.text.len() - newline.len() - base.len());
        }
    }
}
