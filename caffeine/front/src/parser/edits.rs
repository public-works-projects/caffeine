use super::Slot;

/// Insert suggested `use` and `arith` lines at one parsed proof slot. The resulting
/// source still has to parse and check independently.
pub fn insert(source: &str, slot: &Slot, lines: &[String]) -> String {
    if slot.insert > source.len()
        || !source.is_char_boundary(slot.insert)
        || !ordered_lines(lines)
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
    let close = (!slot.complete).then_some("close");
    for line in lines.iter().map(String::as_str).chain(close) {
        updated.push_str(&slot.indent);
        updated.push_str(line);
        updated.push_str(newline);
    }
    if inline {
        updated.push_str(leading);
    }
    updated.push_str(&source[slot.insert..]);
    updated
}

fn ordered_lines(lines: &[String]) -> bool {
    let mut arithmetic = false;
    lines.iter().all(|line| {
        if line.contains(['\r', '\n']) {
            return false;
        }
        if line.starts_with("arith ") {
            arithmetic = true;
            return true;
        }
        !arithmetic && line.starts_with("use ")
    })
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
