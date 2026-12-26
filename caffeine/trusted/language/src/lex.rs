use crate::{Result, Span, fail};

pub fn word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

// Preserve earlier declarations and equalities using this contextual name.
pub fn lift_keyword(next: &str, declared: bool) -> bool {
    !matches!(next, "=" | "by" | "and" | "or" | "implies" | "iff") && !(next == "(" && declared)
}

pub fn reserved(text: &str) -> bool {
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
            | "done"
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

pub fn tokens(source: &str, mut comment: impl FnMut(Span)) -> Result<Vec<Span>> {
    if source.len() > crate::MAX_SOURCE_BYTES {
        return fail("unsupported", 0..0, "Caffeine accepts at most 65536 bytes");
    }
    let mut tokens: Vec<Span> = Vec::new();
    let mut chars = source.char_indices().peekable();
    while let Some((start, c)) = chars.next() {
        // Some editors put a byte-order mark first. It says nothing.
        if c.is_whitespace() || start == 0 && c == '\u{feff}' {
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
        // A token has at least one byte, so the limit above bounds them too.
        // A name is short, a number may be long.
        let (longest, message) = match c.is_ascii_digit() {
            true => (4096, "A number has at most 4096 digits"),
            false => (128, "A name has at most 128 bytes"),
        };
        if end - start > longest {
            return fail("unsupported", start..end, message);
        }
        tokens.push(start..end);
    }
    tokens.push(source.len()..source.len());
    Ok(tokens)
}
