use crate::{Result, Span, fail};

pub(crate) fn word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

// Preserve earlier declarations and equalities using this contextual name.
pub(crate) fn lift_keyword(next: &str, declared: bool) -> bool {
    !matches!(next, "=" | "by" | "and" | "or" | "implies" | "iff") && !(next == "(" && declared)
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
            | "unpack"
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
    let mut tokens: Vec<Span> = Vec::new();
    // An empty argument list has no semantic tokens. The byte limit
    // still bounds the raw spans retained for highlighting and edits.
    let mut count = 0_usize;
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
        if c == ')' && tokens.last().is_some_and(|s| &source[s.clone()] == "(") {
            count -= 1;
        } else {
            count += 1;
        }
        if count > 8192 + usize::from(c == '(') || end - start > 128 {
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
