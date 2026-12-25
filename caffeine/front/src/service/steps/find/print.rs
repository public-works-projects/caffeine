//! Turn rows into lines of text, and remember which row a line came from.
use super::form::{Forms, T};
use super::page::{Arm, Block, Cite, Line, Row, Word};
use super::plan::Shape;
use super::style::{Style, short_names};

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
            Cite::Rule(rule) => self.forms.show_call(&rule.rule, &rule.args),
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
                    self.put(depth, format!("assume {}", self.forms.show_premise(*form)));
                }
                Row::Line(line) => self.put(depth, self.line(line)),
                Row::Case(arm) => {
                    self.next += 1;
                    match arm.word {
                        Word::Form => drop(self.form_case(arm, depth)),
                        _ => self.case(arm, depth),
                    }
                }
                Row::Block(block) => {
                    self.next += 1;
                    let yes_no = matches!(&block.arms[..], [_, no] if no.word == Word::Else);
                    if let Shape::Match(value) = block.shape {
                        self.match_of(value, block, depth);
                    } else if block.gives.is_none() && block.shape == Shape::If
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

    /// `match v { A(x) { .. } else { .. } }`. Cases that read the same and
    /// use no part are its `else`.
    fn match_of(&mut self, value: T, block: &Block, depth: usize) {
        self.frame(depth, format!("match {} {{", self.forms.show_term(value)));
        let mut cases = vec![];
        for arm in &block.arms {
            let before = std::mem::take(&mut self.lines);
            let (head, plain) = self.form_case(arm, depth + 1);
            let mut lines = std::mem::replace(&mut self.lines, before);
            lines[0].text.drain(..head.len());
            cases.push((head, plain, lines));
        }
        let reads = |lines: &[Text]| -> Vec<(usize, String)> {
            let lines = lines.iter().map(|line| (line.depth, line.text.clone()));
            lines.collect()
        };
        let bodies: Vec<_> = cases.iter().map(|(_, _, lines)| reads(lines)).collect();
        let plain: Vec<_> = (0..cases.len()).filter(|&i| cases[i].1).collect();
        let same = |&i: &usize| -> Vec<usize> {
            let same = plain.iter().copied();
            same.filter(|&j| bodies[i] == bodies[j]).collect()
        };
        let most = plain.iter().map(same);
        let mut rest = most.max_by_key(Vec::len).unwrap_or_default();
        // A heading has to name some form.
        if rest.len() == cases.len() {
            rest.remove(0);
        }
        if rest.len() < 2 {
            rest.clear();
        }
        let mut last = None;
        for (i, (head, _, mut lines)) in cases.into_iter().enumerate() {
            if rest.contains(&i) {
                last.get_or_insert(lines);
                continue;
            }
            lines[0].text.insert_str(0, &head);
            self.lines.append(&mut lines);
        }
        if let Some(mut lines) = last {
            lines[0].text.insert_str(0, "else");
            self.lines.append(&mut lines);
        }
        self.frame(depth, "}");
    }

    /// Print a case, and say its heading and whether it uses no part.
    fn form_case(&mut self, arm: &Arm, depth: usize) -> (String, bool) {
        let forms = self.forms;
        let (Word::Case | Word::Form, Some((value, form))) = (arm.word, forms.test(arm.guard))
        else {
            self.headed("else", arm, depth);
            return ("else".into(), false);
        };
        let outer = forms.short.borrow().len();
        for part in &form.parts {
            let name = short_names(part.0).find(|name| forms.is_free(name));
            forms.shorten(
                forms.make(part.0, Some([value].into())),
                name.expect("a free name"),
            );
        }
        let head = |names: Vec<String>| match names.is_empty() {
            true => form.name.to_owned(),
            false => format!("{}({})", form.name, names.join(", ")),
        };
        let names = |unused: &str| -> Vec<String> {
            let short = forms.short.borrow();
            let names = short[outer..].iter().map(|known| match known.used {
                false if !unused.is_empty() => unused.to_owned(),
                _ => known.name.clone(),
            });
            names.collect()
        };
        let long = head(names(""));
        let first = self.lines.len();
        self.headed(&long, arm, depth);
        let plain = !forms.short.borrow()[outer..].iter().any(|known| known.used);
        let short = head(names("_"));
        self.lines[first].text.replace_range(..long.len(), &short);
        forms.short.borrow_mut().truncate(outer);
        (short, plain)
    }

    fn case(&mut self, arm: &Arm, depth: usize) {
        let guard = self.forms.show(arm.guard);
        let head = match arm.word {
            Word::Case | Word::Below | Word::Form => guard,
            Word::ElseCase => format!("else {guard}"),
            Word::Else => "else".to_owned(),
        };
        self.headed(&head, arm, depth);
    }

    fn headed(&mut self, head: &str, arm: &Arm, depth: usize) {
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
