pub(super) fn join(text: &str) -> Result<String, String> {
    let mut output = String::new();
    let mut parentheses = 0;
    for original in text.lines() {
        let line = expression_line(original, &mut parentheses)?.trim();
        if line.is_empty() {
            continue;
        }
        let line = if line
            .strip_prefix("theorem")
            .is_some_and(|tail| tail.trim() == "{")
        {
            "theorem {"
        } else if line.split_whitespace().eq(["show", "false"]) {
            "show false"
        } else {
            line
        };
        output.push_str(line);
        output.push(if parentheses == 0 { '\n' } else { ' ' });
    }
    if parentheses != 0 {
        return Err("unclosed snapshot parentheses".into());
    }
    Ok(output)
}

fn expression_line<'a>(line: &'a str, parentheses: &mut usize) -> Result<&'a str, String> {
    let mut quoted = false;
    let mut escaped = false;
    for (offset, ch) in line.char_indices() {
        if quoted {
            if ch == '"' && !escaped {
                quoted = false;
            }
            escaped = ch == '\\' && !escaped;
        } else {
            match ch {
                '"' => quoted = true,
                '(' => *parentheses += 1,
                ')' => {
                    *parentheses = parentheses
                        .checked_sub(1)
                        .ok_or("unmatched snapshot parenthesis")?
                }
                '/' if line[offset..].starts_with("//") => return Ok(&line[..offset]),
                _ => (),
            }
        }
    }
    if quoted {
        return Err("unterminated snapshot metadata quotation".into());
    }
    Ok(line)
}
