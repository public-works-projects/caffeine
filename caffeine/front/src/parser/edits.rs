use super::Slot;

/// Insert suggested `use`, `arith` and `close P` lines at one parsed proof slot. The resulting
/// source still has to parse and check independently.
pub fn insert(source: &str, slot: &Slot, lines: &[String]) -> String {
    if !lines.iter().all(|line| {
        line.starts_with("use ") || line.starts_with("arith ") || line.starts_with("close ")
    }) {
        return source.to_owned();
    }
    insert_working(source, slot, lines)
}

// Internal generators may also write structured working. Keep the public
// flat edit API restricted to one ordinary proof step per line.
pub(crate) fn insert_working(source: &str, slot: &Slot, lines: &[String]) -> String {
    if slot.insert > source.len()
        || !source.is_char_boundary(slot.insert)
        || lines.iter().any(|line| line.contains(['\r', '\n']))
        || (slot.complete && lines.is_empty())
    {
        return source.to_owned();
    }
    let (leading, _) = indent_before(source, slot.insert);
    let newline = if source.contains("\r\n") {
        "\r\n"
    } else if source.contains('\r') && !source.contains('\n') {
        "\r"
    } else {
        "\n"
    };
    let inline = line_start(source, slot.insert) != slot.insert;
    let mut updated = source[..slot.insert].to_owned();
    if inline {
        updated.push_str(newline);
    }
    if let Some(indent) = &slot.implicit_else {
        updated.push_str(indent);
        updated.push_str("else {");
        updated.push_str(newline);
    }
    let close = (!slot.complete).then_some("close");
    for line in lines.iter().map(String::as_str).chain(close) {
        updated.push_str(&slot.indent);
        updated.push_str(line);
        updated.push_str(newline);
    }
    if let Some(indent) = &slot.implicit_else {
        updated.push_str(indent);
        updated.push('}');
        updated.push_str(newline);
    }
    if inline {
        updated.push_str(leading);
    }
    updated.push_str(&source[slot.insert..]);
    updated
}

pub(super) fn line_start(source: &str, offset: usize) -> usize {
    source[..offset]
        .rfind(['\r', '\n'])
        .map_or(0, |index| index + 1)
}

pub(super) fn indent_before(source: &str, offset: usize) -> (&str, bool) {
    let prefix = &source[line_start(source, offset)..offset];
    let trimmed = prefix.trim_start_matches(char::is_whitespace);
    (&prefix[..prefix.len() - trimmed.len()], trimmed.is_empty())
}
