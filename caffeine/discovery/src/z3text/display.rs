use super::{sexpr::SExpr, source_name};
use std::collections::BTreeSet;

fn collect_source_names(tree: &SExpr<'_>, names: &mut BTreeSet<String>) {
    match tree {
        SExpr::Atom(atom) => names.extend(source_name(atom)),
        SExpr::List(items) => {
            for item in items {
                collect_source_names(item, names);
            }
        }
    }
}

pub(super) struct Display {
    source_names: BTreeSet<String>,
    text: String,
}

impl Display {
    pub(super) fn new(tree: &SExpr<'_>) -> Self {
        let mut source_names = BTreeSet::new();
        collect_source_names(tree, &mut source_names);
        Self {
            source_names,
            text: String::new(),
        }
    }

    pub(super) fn into_term(mut self, tree: &SExpr<'_>) -> String {
        self.term(tree);
        self.text
    }

    pub(super) fn into_event(mut self, kind: &str, head: &SExpr<'_>, args: &[SExpr<'_>]) -> String {
        self.text.push_str(kind);
        self.text.push(' ');
        self.application(head, args);
        self.text
    }

    fn name(&mut self, atom: &str) {
        if let Some(name) = source_name(atom) {
            self.text.push_str(&name);
        } else if self.source_names.contains(atom) {
            // Render an unencoded solver name distinctly from the source name.
            self.text.push('|');
            self.text.push_str(atom);
            self.text.push('|');
        } else {
            self.text.push_str(atom);
        }
    }

    fn raw(&mut self, tree: &SExpr<'_>) {
        match tree {
            SExpr::Atom(atom) => self.text.push_str(atom),
            SExpr::List(items) => {
                self.text.push('(');
                for (index, item) in items.iter().enumerate() {
                    if index > 0 {
                        self.text.push(' ');
                    }
                    self.raw(item);
                }
                self.text.push(')');
            }
        }
    }

    fn term(&mut self, tree: &SExpr<'_>) {
        let SExpr::List(list) = tree else {
            self.name(tree.atom().expect("atom"));
            return;
        };
        let Some((head, args)) = list.split_first() else {
            self.text.push_str("()");
            return;
        };
        self.compound(tree, head, args);
    }

    fn compound(&mut self, tree: &SExpr<'_>, head: &SExpr<'_>, args: &[SExpr<'_>]) {
        match head.atom() {
            Some(operator @ ("forall" | "exists" | "lambda" | "let"))
                if self.binders(operator, args) => {}
            Some("!") if self.annotation(args) => {}
            Some("not") if args.len() == 1 => {
                self.text.push_str("(not ");
                self.term(&args[0]);
                self.text.push(')');
            }
            Some(operator @ ("and" | "or")) if args.len() > 1 => {
                self.infix(args, operator);
            }
            Some(operator @ ("=" | "=>" | "<" | "<=" | ">" | ">=" | "+" | "-" | "*"))
                if args.len() == 2 =>
            {
                self.infix(
                    args,
                    if operator == "=>" {
                        "implies"
                    } else {
                        operator
                    },
                );
            }
            Some("ite") if args.len() == 3 => self.conditional(&args[0], &args[1], &args[2]),
            // These special forms have structural arguments that are not terms.
            Some("_" | "as" | "match" | "forall" | "exists" | "lambda" | "let" | "!") => {
                self.raw(tree);
            }
            _ => self.application(head, args),
        }
    }

    fn conditional(&mut self, condition: &SExpr<'_>, yes: &SExpr<'_>, no: &SExpr<'_>) {
        self.text.push_str("(if ");
        self.term(condition);
        self.text.push_str(" then ");
        self.term(yes);
        self.text.push_str(" else ");
        self.term(no);
        self.text.push(')');
    }

    fn infix(&mut self, terms: &[SExpr<'_>], operator: &str) {
        self.text.push('(');
        for (index, term) in terms.iter().enumerate() {
            if index > 0 {
                self.text.push(' ');
                self.text.push_str(operator);
                self.text.push(' ');
            }
            self.term(term);
        }
        self.text.push(')');
    }

    fn application(&mut self, head: &SExpr<'_>, args: &[SExpr<'_>]) {
        if let Some(atom) = head.atom() {
            self.name(atom);
        } else {
            // Qualified and indexed heads keep their SMT-LIB form.
            self.raw(head);
        }
        self.text.push('(');
        self.arguments(args);
        self.text.push(')');
    }

    fn arguments(&mut self, args: &[SExpr<'_>]) {
        for (index, arg) in args.iter().enumerate() {
            if index > 0 {
                self.text.push_str(", ");
            }
            self.term(arg);
        }
    }

    fn binders(&mut self, operator: &str, args: &[SExpr<'_>]) -> bool {
        let [SExpr::List(entries), body] = args else {
            return false;
        };
        let pairs: Option<Vec<_>> = entries
            .iter()
            .map(|entry| match entry.list()? {
                [SExpr::Atom(name), value] => Some((*name, value)),
                _ => None,
            })
            .collect();
        let Some(pairs) = pairs else {
            return false;
        };
        self.text.push('(');
        self.text.push_str(operator);
        self.text.push(' ');
        for (index, (name, value)) in pairs.into_iter().enumerate() {
            if index > 0 {
                self.text.push_str(", ");
            }
            self.name(name);
            self.text
                .push_str(if operator == "let" { " = " } else { ": " });
            self.term(value);
        }
        self.text
            .push_str(if operator == "let" { " in " } else { ". " });
        self.term(body);
        self.text.push(')');
        true
    }

    fn annotation(&mut self, args: &[SExpr<'_>]) -> bool {
        let Some((body, mut attrs)) = args.split_first() else {
            return false;
        };
        let mut pairs = Vec::new();
        while let Some((attr, rest)) = attrs.split_first() {
            let Some(key) = attr.atom().and_then(|name| name.strip_prefix(':')) else {
                return false;
            };
            let (value, rest) = match rest.split_first() {
                Some((node, tail)) if !is_attribute(node) => (Some(node), tail),
                _ => (None, rest),
            };
            pairs.push((key, value));
            attrs = rest;
        }

        self.text.push('(');
        self.term(body);
        for (key, value) in pairs {
            self.attribute(key, value);
        }
        self.text.push(')');
        true
    }

    fn attribute(&mut self, key: &str, value: Option<&SExpr<'_>>) {
        if let ("pattern", Some(SExpr::List(terms))) = (key, value) {
            self.text.push_str(" trigger {");
            self.arguments(terms);
            self.text.push('}');
        } else {
            self.text.push_str(" @");
            self.text.push_str(key);
            if let Some(value) = value {
                self.text.push('(');
                match (key, value) {
                    ("no-pattern", term) => self.term(term),
                    ("qid" | "named" | "skolemid", SExpr::Atom(atom)) => self.name(atom),
                    _ => self.raw(value),
                }
                self.text.push(')');
            }
        }
    }
}

fn is_attribute(tree: &SExpr<'_>) -> bool {
    tree.atom().is_some_and(|atom| atom.starts_with(':'))
}
