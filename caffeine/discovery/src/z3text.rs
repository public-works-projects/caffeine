mod display;
mod sexpr;
#[cfg(test)]
mod tests;

use self::{display::Display, sexpr::SExpr};
use caffeine_kernel::syntax::Expr;

pub type Binding = (String, Vec<Expr>);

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

/// Render an observed SMT-LIB expression for inspection. This output may
/// contain solver-specific forms that the Caffeine source parser cannot read.
pub fn render(input: &str) -> Result<String, String> {
    let expression = SExpr::parse(input)?;
    Ok(Display::new(&expression).into_term(&expression))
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
    let Ok(tree) = SExpr::parse(payload) else {
        return (input.to_owned(), None);
    };
    let Some((head, args)) = tree.list().and_then(<[_]>::split_first) else {
        return (input.to_owned(), None);
    };
    let display = Display::new(&tree).into_event(kind, head, args);
    let hint = || {
        Some((
            source_name(head.atom()?)?,
            args.iter().map(binding_expr).collect::<Option<_>>()?,
        ))
    };
    (display, hint())
}
