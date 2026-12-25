//! One edit of the submitted text that holds all new lines. The words of
//! the page between two gaps stay as they are.
use super::form::Forms;
use super::gaps::Gap;
use super::page::Row;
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

/// The case around new lines, where it stands on one line: `A { B by r }`.
struct Inline<'l> {
    /// Right after its opening brace.
    start: usize,
    says: &'l str,
}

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
            for (term, name) in &gap.names {
                self.forms.shorten(*term, name.clone());
            }
            match &gap.rows[..] {
                [Row::Case(arm)] if gap.other => printer.other(arm),
                rows => printer.print(rows, 0),
            }
            let mut lines = printer.lines;
            self.forms.short.borrow_mut().clear();
            if self.needs_close && i + 1 == gaps.len() {
                lines.push(Text::frame(0, "close"));
            }
            if lines.is_empty() {
                continue;
            }
            let done = edit.as_ref().map_or(0, |edit| edit.end);
            let inline = self.inline(gap.end);
            let inline = inline.filter(|case| case.start >= done && !gap.other);
            let start = inline.as_ref().map_or(gap.end, |case| case.start);
            let edit = edit.get_or_insert_with(|| Edit {
                start,
                end: start,
                text: String::new(),
                placed: vec![],
            });
            edit.text += &self.source[edit.end..start];
            edit.end = gap.end;
            match inline {
                _ if gap.other => self.fill_other(edit, i, lines),
                Some(case) => self.fill_inline(edit, i, &case, lines),
                None => self.fill(edit, i, lines),
            }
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

    fn inline(&self, end: usize) -> Option<Inline<'_>> {
        if !self.source[end..].starts_with('}') {
            return None;
        }
        let left = self.left(end);
        let mut open = 1;
        let brace = left.rmatch_indices(['{', '}']).find(|(_, brace)| {
            open += if *brace == "}" { 1 } else { -1 };
            open == 0
        });
        let says = &left[brace?.0 + 1..];
        let (start, says) = (end - says.len(), says.trim());
        Some(Inline { start, says })
    }

    /// One new line in an empty case stays on the line of its heading.
    /// Otherwise the case is broken into lines.
    fn fill_inline(&self, edit: &mut Edit, gap: usize, case: &Inline, mut lines: Vec<Text>) {
        let left = self.left(case.start);
        if let ("", [line]) = (case.says, &lines[..])
            && (left.chars().count() + line.text.chars().count() + 3) <= self.style.one_line_case
        {
            let line = lines.remove(0);
            edit.text += " ";
            let start = edit.start + edit.text.len();
            edit.text += &line.text;
            let span = start..edit.start + edit.text.len();
            edit.text += " ";
            edit.placed.push(Placed { gap, line, span });
            return;
        }
        let base = &left[..left.len() - left.trim_start().len()];
        let (newline, unit) = (self.newline(), self.unit(case.start));
        edit.text += &format!("{newline}{base}");
        if !case.says.is_empty() {
            edit.text += &format!("{unit}{}{newline}{base}", case.says);
        }
        self.put(edit, gap, lines, base, unit);
    }

    /// ` else {` right after the brace of the `if`, and the lines below it.
    fn fill_other(&self, edit: &mut Edit, gap: usize, lines: Vec<Text>) {
        let left = self.left(edit.end);
        let base = &left[..left.len() - left.trim_start().len()];
        edit.text += " ";
        self.put(edit, gap, lines, base, "");
        let kept = edit.text.len() - self.newline().len() - base.len();
        edit.text.truncate(kept);
    }

    fn newline(&self) -> &'static str {
        match self.source.contains("\r\n") {
            true => "\r\n",
            false => "\n",
        }
    }

    /// What the page indents with: a tab, if the nearest indented line
    /// above does.
    fn unit(&self, at: usize) -> &'static str {
        let mut above = self.source[..at].rsplit(['\r', '\n']);
        let indented = above.find(|line| line.starts_with([' ', '\t']) && !line.trim().is_empty());
        match indented.is_some_and(|line| line.starts_with('\t')) {
            true => "\t",
            false => "    ",
        }
    }

    fn fill(&self, edit: &mut Edit, gap: usize, lines: Vec<Text>) {
        let left = self.left(edit.end);
        let base = &left[..left.len() - left.trim_start().len()];
        let inside = self.source[edit.end..].starts_with('}');
        if !left.trim().is_empty() {
            edit.text += self.newline();
            edit.text += base;
        }
        let unit = self.unit(edit.end);
        self.put(edit, gap, lines, base, if inside { unit } else { "" });
    }

    /// Each line below `base`, with `inside` before it.
    fn put(&self, edit: &mut Edit, gap: usize, lines: Vec<Text>, base: &str, inside: &str) {
        let (newline, unit) = (self.newline(), self.unit(edit.end));
        for line in lines {
            if line.text.is_empty() {
                let kept = edit.text.trim_end_matches([' ', '\t']).len();
                edit.text.truncate(kept);
                edit.text += newline;
                edit.text += base;
                continue;
            }
            edit.text += inside;
            edit.text += &unit.repeat(line.depth);
            let start = edit.start + edit.text.len();
            edit.text += &line.text;
            let span = start..edit.start + edit.text.len();
            edit.text += newline;
            edit.text += base;
            edit.placed.push(Placed { gap, line, span });
        }
    }
}
