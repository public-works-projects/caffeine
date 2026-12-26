//! A name in a heading of `match` that is perhaps a misspelt form. Such a
//! name stands for whatever is there, so nothing is wrong and no answer
//! depends on this. It looks at words alone, to speak in a refused file too.
use caffeine_language::{Span, lex};
use std::collections::BTreeMap;

// The type of a form, and those of its parts.
type Form<'a> = (&'a str, Vec<&'a str>);

pub struct Hint {
    pub message: String,
    pub span: Span,
}

#[derive(Default)]
struct Words<'a> {
    text: Vec<&'a str>,
    // Where the braces that open here close, and where each word stands.
    close: Vec<usize>,
    places: BTreeMap<&'a str, Vec<usize>>,
    forms: BTreeMap<&'a str, Form<'a>>,
    // The types of results and parts, and of the inputs of each statement.
    results: BTreeMap<&'a str, &'a str>,
    inputs: BTreeMap<&'a str, BTreeMap<&'a str, &'a str>>,
}

pub fn hints(source: &str) -> Vec<Hint> {
    let Ok(tokens) = lex::tokens(source, |_| {}) else {
        return vec![];
    };
    let text: Vec<_> = tokens.iter().map(|span| &source[span.clone()]).collect();
    // Something may be called `match`. Then the word alone does not tell.
    let declares = ["spec", "postulate", "predicate", "function", "def"];
    let named = |pair: &[&str]| pair[1] == "match" && declares.contains(&pair[0]);
    if text.windows(2).any(named) {
        return vec![];
    }
    let mut words = Words {
        close: vec![tokens.len(); tokens.len()],
        text,
        ..Words::default()
    };
    words.declared();
    let (mut found, mut scope) = (vec![], "");
    for at in 0..tokens.len() {
        match words.text[at] {
            "spec" | "proof" => scope = words.at(at + 1),
            "match" => words.headings(at, scope, &mut found),
            _ => {}
        }
    }
    found.sort_by_key(|(at, _)| *at);
    let hint = |(at, message): (usize, String)| Hint {
        message,
        span: tokens[at].clone(),
    };
    found.into_iter().map(hint).collect()
}

fn capital(name: &str) -> bool {
    name.starts_with(char::is_uppercase)
}

// Whether one mistake of the fingers makes one of the other: a letter too
// many, too few or another one, or two in the wrong order.
fn near(one: &str, other: &str) -> bool {
    let letters = |name: &str| name.to_lowercase().chars().collect::<Vec<_>>();
    let (one, other) = (letters(one), letters(other));
    let same = one.iter().zip(&other).take_while(|(a, b)| a == b).count();
    let (one, other) = (&one[same..], &other[same..]);
    let ends = one.iter().rev().zip(other.iter().rev());
    let same = ends.take_while(|(a, b)| a == b).count();
    match (&one[..one.len() - same], &other[..other.len() - same]) {
        ([a, b], [c, d]) => (a, b) == (d, c),
        (one, other) => one.len() <= 1 && other.len() <= 1,
    }
}

impl<'a> Words<'a> {
    fn at(&self, at: usize) -> &'a str {
        self.text.get(at).copied().unwrap_or_default()
    }

    // Whether a declaration or a proof begins here, even if a brace before it
    // is missing.
    fn begins(&self, at: usize) -> bool {
        let before = at.checked_sub(1).map_or("", |before| self.text[before]);
        match self.text[at] {
            "sort" | "predicate" | "function" | "spec" | "postulate" | "proof" => true,
            "data" => self.at(at + 2) == "{",
            "def" => {
                let next = self.at(at + 2);
                matches!(next, "(" | "->" | "{" | "decreases") && !matches!(before, "by" | "(")
            }
            _ => false,
        }
    }

    // What the file declares, wherever it stands.
    fn declared(&mut self) {
        let mut open = vec![];
        for at in 0..self.text.len() {
            let (word, name) = (self.text[at], self.at(at + 1));
            self.places.entry(word).or_default().push(at);
            if self.begins(at) {
                open.clear();
            }
            match word {
                "{" => open.push(at),
                "}" => {
                    if let Some(from) = open.pop() {
                        self.close[from] = at;
                    }
                }
                "function" | "def" if open.is_empty() => {
                    let list = self.list(at + 2).0;
                    if self.at(list) == "->" {
                        self.results.insert(name, self.at(list + 1));
                    }
                }
                "spec" if open.is_empty() => {
                    let inputs = self.list(at + 2).1.into_iter().collect();
                    self.inputs.insert(name, inputs);
                }
                "data" if open.is_empty() && self.at(at + 2) == "{" => self.data(name, at + 3),
                _ => {}
            }
        }
    }

    // `(a: A, b: B)`, if it stands here, and the place behind it.
    fn list(&self, mut at: usize) -> (usize, Vec<(&'a str, &'a str)>) {
        let mut inputs = vec![];
        if self.at(at) != "(" {
            return (at, inputs);
        }
        while !matches!(self.at(at), ")" | "{" | "}" | "") {
            if self.at(at) == ":" {
                inputs.push((self.at(at - 1), self.at(at + 1)));
            }
            at += 1;
        }
        (at + 1, inputs)
    }

    fn data(&mut self, name: &'a str, mut at: usize) {
        while !matches!(self.at(at), "}" | "{" | "") {
            let form = self.at(at);
            let (next, parts) = self.list(at + 1);
            self.results.extend(parts.iter().copied());
            if form != "," {
                let sorts = parts.into_iter().map(|part| part.1).collect();
                self.forms.insert(form, (name, sorts));
            }
            at = next;
        }
    }

    // The headings of the block that begins here.
    fn headings(&self, at: usize, scope: &str, found: &mut Vec<(usize, String)>) {
        let Some(mut types) = self.values(at + 1, scope) else {
            return;
        };
        let Some(mut at) = self.brace(at + 1) else {
            return;
        };
        let (end, mut headings) = (self.close[at], vec![]);
        at += 1;
        while at < end
            && let Some(open) = self.brace(at)
        {
            headings.push((at, open));
            at = self.close[open] + 1;
        }
        // The other headings show a type that the value does not.
        for &(from, open) in &headings {
            self.heading(from, open, &mut types, &mut |_, _| {});
        }
        for &(from, open) in &headings {
            let inside = open..self.close[open];
            self.heading(from, open, &mut types, &mut |at, sort| {
                let name = self.text[at];
                let places = &self.places[name];
                let next = places.partition_point(|place| *place < inside.start);
                if places.get(next).is_none_or(|place| *place >= inside.end) {
                    found.extend(self.message(name, sort).map(|message| (at, message)));
                }
            });
        }
    }

    // The brace that ends the text before it. None if it is no heading.
    fn brace(&self, mut at: usize) -> Option<usize> {
        loop {
            match self.at(at) {
                "{" => return Some(at),
                "" | "}" | "match" | "by" | "spec" | "proof" => return None,
                _ => at += 1,
            }
        }
    }

    // The types of the values after `match`, as far as words show them.
    fn values(&self, mut at: usize, scope: &str) -> Option<Vec<Option<&'a str>>> {
        let end = self.brace(at)?;
        let (mut types, mut depth, mut first) = (vec![], 0, true);
        while at < end {
            let word = self.at(at);
            if first {
                let input = self.inputs.get(scope).and_then(|all| all.get(word));
                let form = self.forms.get(word).map(|form| &form.0);
                let sort = input.or(form).or_else(|| self.results.get(word));
                types.push(sort.copied());
            }
            match word {
                "(" => depth += 1,
                ")" => depth -= 1,
                _ => {}
            }
            first = word == "," && depth == 0;
            at += 1;
        }
        Some(types)
    }

    // Each name with a capital letter that is no form, and the type there.
    fn heading(
        &self,
        from: usize,
        open: usize,
        types: &mut [Option<&'a str>],
        name: &mut dyn FnMut(usize, Option<&'a str>),
    ) {
        // The forms around this place, and which part of each it is.
        let mut around: Vec<(Option<&Form>, usize)> = vec![];
        let mut value = 0;
        for at in from..open {
            match self.text[at] {
                "(" => around.push((self.forms.get(self.at(at.saturating_sub(1))), 0)),
                ")" => {
                    around.pop();
                }
                "," => match around.last_mut() {
                    Some(part) => part.1 += 1,
                    None => value += 1,
                },
                word => {
                    let form = self.forms.get(word);
                    if let ([], Some((sort, _)), Some(kind)) =
                        (&around[..], form, types.get_mut(value))
                    {
                        kind.get_or_insert(sort);
                    }
                    if form.is_none() && capital(word) && self.at(at + 1) != "(" {
                        let sort = match around.last() {
                            Some((form, part)) => form.and_then(|form| form.1.get(*part)).copied(),
                            None => types.get(value).copied().flatten(),
                        };
                        name(at, sort);
                    }
                }
            }
        }
    }

    // None if the type has no forms: its declaration is not finished.
    fn message(&self, name: &str, sort: Option<&str>) -> Option<String> {
        let forms = self.forms.iter().filter(|form| Some(form.1.0) == sort);
        let forms: Vec<_> = forms.map(|form| form.0).collect();
        let meant = match forms.iter().find(|form| near(name, form)) {
            Some(form) => format!(". Did you mean `{form}`?"),
            None => String::new(),
        };
        let known = sort.is_none() || !forms.is_empty();
        known.then(|| format!("`{name}` is not a form{meant}"))
    }
}
