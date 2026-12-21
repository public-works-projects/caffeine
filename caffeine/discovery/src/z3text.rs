use caffeine_kernel::syntax::Expr;
use std::collections::BTreeSet;

const MAX_INPUT_BYTES: usize = 1024 * 1024;
const MAX_NESTING: usize = 128;

pub type Binding = (String, Vec<Expr>);

#[derive(Debug)]
enum SExpr<'a> {
    Atom(&'a str),
    List(Vec<SExpr<'a>>),
}

impl<'a> SExpr<'a> {
    fn atom(&self) -> Option<&'a str> {
        match self {
            Self::Atom(atom) => Some(atom),
            Self::List(_) => None,
        }
    }

    fn list(&self) -> Option<&[Self]> {
        match self {
            Self::Atom(_) => None,
            Self::List(items) => Some(items),
        }
    }
}

struct Reader<'a> {
    input: &'a str,
    pos: usize,
}

impl<'a> Reader<'a> {
    fn parse(input: &'a str) -> Result<SExpr<'a>, String> {
        if input.len() > MAX_INPUT_BYTES {
            return Err("solver expression exceeds the inspection size limit".into());
        }
        let mut reader = Self { input, pos: 0 };
        let value = reader.value(0)?;
        reader.skip_trivia();
        if reader.pos != input.len() {
            return Err(reader.error("trailing input after expression"));
        }
        Ok(value)
    }

    fn peek(&self) -> Option<u8> {
        self.input.as_bytes().get(self.pos).copied()
    }

    fn skip_trivia(&mut self) {
        loop {
            match self.peek() {
                Some(byte) if byte.is_ascii_whitespace() => self.pos += 1,
                Some(b';') => {
                    while !matches!(self.peek(), None | Some(b'\n' | b'\r')) {
                        self.pos += 1;
                    }
                }
                _ => break,
            }
        }
    }

    fn value(&mut self, depth: usize) -> Result<SExpr<'a>, String> {
        if depth >= MAX_NESTING {
            return Err(self.error("solver expression exceeds the inspection nesting limit"));
        }
        self.skip_trivia();
        match self.peek() {
            Some(b'(') => {
                self.pos += 1;
                let mut values = Vec::new();
                loop {
                    self.skip_trivia();
                    match self.peek() {
                        Some(b')') => {
                            self.pos += 1;
                            return Ok(SExpr::List(values));
                        }
                        None => return Err(self.error("unterminated list")),
                        _ => values.push(self.value(depth + 1)?),
                    }
                }
            }
            Some(b')') => Err(self.error("unexpected closing parenthesis")),
            Some(delimiter @ (b'|' | b'"')) => self.quoted_atom(delimiter),
            Some(_) => {
                let start = self.pos;
                while let Some(byte) = self.peek() {
                    if byte.is_ascii_whitespace()
                        || matches!(byte, b'(' | b')' | b'|' | b'"' | b';')
                    {
                        break;
                    }
                    self.pos += 1;
                }
                Ok(SExpr::Atom(&self.input[start..self.pos]))
            }
            None => Err(self.error("expected an expression")),
        }
    }

    fn quoted_atom(&mut self, delimiter: u8) -> Result<SExpr<'a>, String> {
        let start = self.pos;
        self.pos += 1;
        while let Some(byte) = self.peek() {
            self.pos += 1;
            if byte != delimiter {
                continue;
            }
            // SMT-LIB string literals use a doubled quote as an escape.
            if delimiter == b'"' && self.peek() == Some(b'"') {
                self.pos += 1;
            } else {
                return Ok(SExpr::Atom(&self.input[start..self.pos]));
            }
        }
        Err(self.error("unterminated quoted token"))
    }

    fn error(&self, description: &str) -> String {
        format!("{description} at byte {}", self.pos)
    }
}

fn symbol_text(atom: &str) -> &str {
    atom.strip_prefix('|')
        .and_then(|inner| inner.strip_suffix('|'))
        .unwrap_or(atom)
}

// Decode only the canonical spelling of a source identifier. A Skolem like
// cf_x!0 must remain distinct from x and cannot be a reconstruction hint.
fn source_name(atom: &str) -> Option<String> {
    let mut wire = symbol_text(atom).strip_prefix("cf_")?;
    let mut name = String::with_capacity(wire.len());
    while !wire.is_empty() {
        if let Some(escaped) = wire.strip_prefix('$') {
            let (hex, rest) = escaped.split_once('$')?;
            if hex.starts_with('0')
                || !hex
                    .bytes()
                    .all(|byte| byte.is_ascii_digit() || (b'A'..=b'F').contains(&byte))
            {
                return None;
            }
            let ch = char::from_u32(u32::from_str_radix(hex, 16).ok()?)?;
            if ch.is_ascii() {
                return None;
            }
            name.push(ch);
            wire = rest;
        } else {
            let byte = wire.as_bytes()[0];
            if !byte.is_ascii_alphanumeric() && byte != b'_' {
                return None;
            }
            name.push(char::from(byte));
            wire = &wire[1..];
        }
    }
    let mut chars = name.chars();
    let first = chars.next()?;
    if (first.is_alphabetic() || first == '_') && chars.all(|ch| ch.is_alphanumeric() || ch == '_')
    {
        Some(name)
    } else {
        None
    }
}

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

struct Display {
    source_names: BTreeSet<String>,
    text: String,
}

impl Display {
    fn new(tree: &SExpr<'_>) -> Self {
        let mut source_names = BTreeSet::new();
        collect_source_names(tree, &mut source_names);
        Self {
            source_names,
            text: String::new(),
        }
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
            Some("ite") if args.len() == 3 => {
                self.text.push_str("(if ");
                self.term(&args[0]);
                self.text.push_str(" then ");
                self.term(&args[1]);
                self.text.push_str(" else ");
                self.term(&args[2]);
                self.text.push(')');
            }
            // These special forms have structural arguments that are not terms.
            Some("_" | "as" | "match" | "forall" | "exists" | "lambda" | "let" | "!") => {
                self.raw(tree);
            }
            _ => self.application(head, args),
        }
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
        self.text.push(')');
        true
    }
}

fn is_attribute(tree: &SExpr<'_>) -> bool {
    tree.atom().is_some_and(|atom| atom.starts_with(':'))
}

/// Render an observed SMT-LIB expression for inspection. This output may
/// contain solver-specific forms that the Caffeine source parser cannot read.
pub fn render(input: &str) -> Result<String, String> {
    let expression = Reader::parse(input)?;
    let mut display = Display::new(&expression);
    display.term(&expression);
    Ok(display.text)
}

fn binding_expr(tree: &SExpr<'_>) -> Option<Expr> {
    match tree {
        SExpr::Atom("false") => Some(Expr::False),
        SExpr::Atom(atom) => source_name(atom).map(Expr::Name),
        SExpr::List(items) => {
            let (head, args) = items.split_first()?;
            let name = source_name(head.atom()?)?;
            if args.is_empty() {
                Some(Expr::Name(name))
            } else {
                Some(Expr::App(
                    name,
                    args.iter().map(binding_expr).collect::<Option<_>>()?,
                ))
            }
        }
    }
}

/// Render an observed event and, for source-shaped quantifier bindings,
/// recover advisory terms. Context and sort validation belong to the caller.
pub fn event(input: &str) -> (String, Option<Binding>) {
    let Some((kind, payload)) = input.split_once(char::is_whitespace) else {
        return (input.to_owned(), None);
    };
    if !matches!(
        kind,
        "queued"
            | "requested"
            | "satisfied"
            | "vetoed"
            | "inconsistent"
            | "simplified_true"
            | "deferred"
    ) {
        return (input.to_owned(), None);
    }
    let Ok(tree) = Reader::parse(payload) else {
        return (input.to_owned(), None);
    };
    let Some((head, args)) = tree.list().and_then(<[_]>::split_first) else {
        return (input.to_owned(), None);
    };
    let mut display = Display::new(&tree);
    display.text.push_str(kind);
    display.text.push(' ');
    display.application(head, args);
    let hint = || {
        Some((
            source_name(head.atom()?)?,
            args.iter().map(binding_expr).collect::<Option<_>>()?,
        ))
    };
    (display.text, hint())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shows_quantification_and_distinct_trigger_groups() {
        let observed = "(forall ((x cf_A)) (! (or (not (cf_P x)) (cf_P (cf_f x))) :pattern ((cf_f x) (cf_P x)) :pattern ((cf_g x)) :qid cf_step :weight 0))";
        assert_eq!(
            render(observed).unwrap(),
            "(forall x: A. (((not P(x)) or P(f(x))) trigger {f(x), P(x)} trigger {g(x)} @qid(step) @weight(0)))"
        );
    }

    #[test]
    fn preserves_simultaneous_lets_and_solver_symbols() {
        let observed = "(let (($x1 (cf_P cf_x!0)) ($x2 cf_x)) (=> $x1 (cf_Q $x2)))";
        assert_eq!(
            render(observed).unwrap(),
            "(let $x1 = P(cf_x!0), $x2 = x in ($x1 implies Q($x2)))"
        );
        assert_eq!(
            render("(forall ((x cf_A)) (= cf_x x))").unwrap(),
            "(forall |x|: A. (x = |x|))"
        );
    }

    #[test]
    fn preserves_quoted_tokens_and_supports_comments() {
        assert_eq!(
            render("(cf_f |a space (or ;) here|  ; comment\n \"their \"\"value\"\"\")").unwrap(),
            "f(|a space (or ;) here|, \"their \"\"value\"\"\")"
        );
    }

    #[test]
    fn renders_qualified_operators_without_dropping_parameters() {
        assert_eq!(
            render("((_ extract 3 0) cf_bits)").unwrap(),
            "(_ extract 3 0)(bits)"
        );
        assert_eq!(
            render("(= (as const (Array Int Bool)) (_ bv1 8))").unwrap(),
            "((as const (Array Int Bool)) = (_ bv1 8))"
        );
    }

    #[test]
    fn decodes_only_canonical_source_names() {
        assert_eq!(
            render("(cf_$3A9$_value cf_var$3BB$)"),
            Ok("Ω_value(varλ)".to_string())
        );
        for invalid in [
            "cf_",
            "cf_0x",
            "cf_foo!0",
            "cf_$03A9$",
            "cf_$3a9$",
            "cf_$41$",
        ] {
            assert!(source_name(invalid).is_none(), "{invalid}");
        }
    }

    #[test]
    fn evidence_bindings_use_source_symbols_and_keep_order() {
        let (display, hint) = event("requested (cf_step cf_a (cf_f cf_b))");
        assert_eq!(display, "requested step(a, f(b))");
        let (name, args) = hint.unwrap();
        assert_eq!(name, "step");
        assert!(matches!(
            &args[..],
            [Expr::Name(a), Expr::App(f, inner)]
                if a == "a" && f == "f" && matches!(&inner[..], [Expr::Name(b)] if b == "b")
        ));
    }

    #[test]
    fn unknown_and_malformed_events_supply_no_hints() {
        assert_eq!(
            event("requested (cf_step (cf_f cf_a!0))").0,
            "requested step(f(cf_a!0))"
        );
        assert!(event("requested (cf_step (cf_f cf_a!0))").1.is_none());
        for raw in [
            "batch (complete 2 2 0 0)",
            "requested incomplete",
            "requested (cf_step",
        ] {
            let (display, hint) = event(raw);
            assert_eq!(display, raw);
            assert!(hint.is_none());
        }
    }

    #[test]
    fn rejects_trailing_input_unclosed_forms_and_large_inputs() {
        for bad in ["", "(x", ")", "a b", "|oops", "\"oops"] {
            assert!(render(bad).is_err(), "{bad}");
        }
        let too_deep = format!("{}x{}", "(".repeat(MAX_NESTING), ")".repeat(MAX_NESTING));
        assert!(render(&too_deep).unwrap_err().contains("nesting"));
        assert!(
            render(&"x".repeat(MAX_INPUT_BYTES + 1))
                .unwrap_err()
                .contains("size")
        );
    }
}
