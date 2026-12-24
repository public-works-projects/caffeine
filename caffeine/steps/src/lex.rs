use crate::{Result, Span, fail};

fn word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

pub(crate) fn reserved(text: &str) -> bool {
    matches!(
        text,
        "sort"
            | "predicate"
            | "function"
            | "spec"
            | "postulate"
            | "proof"
            | "assume"
            | "implies"
            | "iff"
            | "lnc"
            | "lem"
            | "close"
            | "by"
            | "todo"
            | "show"
            | "use"
            | "allow"
            | "and"
            | "or"
            | "not"
            | "forall"
            | "exists"
            | "true"
            | "false"
            | "if"
            | "else"
    )
}

pub(crate) fn tokens(source: &str, mut comment: impl FnMut(Span)) -> Result<Vec<Span>> {
    if source.len() > crate::MAX_SOURCE_BYTES {
        return fail("unsupported", 0..0, "Steps accepts at most 65536 bytes");
    }
    let mut tokens = Vec::new();
    let mut chars = source.char_indices().peekable();
    while let Some((start, c)) = chars.next() {
        if c.is_whitespace() {
            continue;
        }
        if source[start..].starts_with("//") {
            while chars.next_if(|(_, c)| !matches!(c, '\n' | '\r')).is_some() {}
            comment(start..chars.peek().map_or(source.len(), |(next, _)| *next));
            continue;
        }
        if word(c) {
            while chars.next_if(|(_, c)| word(*c)).is_some() {}
        } else if source[start..].starts_with("->") {
            chars.next();
        }
        let end = chars.peek().map_or(source.len(), |(next, _)| *next);
        if tokens.len() >= 8192 || end - start > 128 {
            return fail(
                "unsupported",
                start..end,
                "Steps token or name limit exceeded",
            );
        }
        tokens.push(start..end);
    }
    tokens.push(source.len()..source.len());
    Ok(tokens)
}
