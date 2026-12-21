#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind<'a> {
    Word(&'a str),
    OpenParen,
    CloseParen,
    OpenBrace,
    CloseBrace,
    Comma,
    Colon,
    Dot,
    Bar,
    Equal,
    Arrow,
    BranchArrow,
    End,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Token<'a> {
    pub(super) kind: Kind<'a>,
    pub(super) start: usize,
    pub(super) end: usize,
}

pub(super) fn lex(input: &str) -> Result<Vec<Token<'_>>, (usize, char)> {
    let mut chars = input.char_indices().peekable();
    let mut tokens = Vec::new();
    while let Some((start, ch)) = chars.next() {
        let kind = match ch {
            ch if ch.is_whitespace() => continue,
            '/' if chars.next_if(|&(_, ch)| ch == '/').is_some() => {
                while chars.next_if(|&(_, ch)| ch != '\n' && ch != '\r').is_some() {}
                continue;
            }
            '(' => Kind::OpenParen,
            ')' => Kind::CloseParen,
            '{' => Kind::OpenBrace,
            '}' => Kind::CloseBrace,
            ',' => Kind::Comma,
            ':' => Kind::Colon,
            '.' => Kind::Dot,
            '|' => Kind::Bar,
            '-' if chars.next_if(|&(_, ch)| ch == '>').is_some() => Kind::Arrow,
            '=' if chars.next_if(|&(_, ch)| ch == '>').is_some() => Kind::BranchArrow,
            '=' => Kind::Equal,
            ch if ch.is_alphabetic() || ch == '_' => {
                while chars
                    .next_if(|&(_, ch)| ch.is_alphanumeric() || ch == '_')
                    .is_some()
                {}
                let end = chars.peek().map_or(input.len(), |&(i, _)| i);
                Kind::Word(&input[start..end])
            }
            _ => return Err((start, ch)),
        };
        let end = chars.peek().map_or(input.len(), |&(i, _)| i);
        tokens.push(Token { kind, start, end });
    }
    tokens.push(Token {
        kind: Kind::End,
        start: input.len(),
        end: input.len(),
    });
    Ok(tokens)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn skips_comments_and_preserves_utf8_byte_positions() {
        let input = "sort Θ // ignored 🙂\r\nfunction f(Θ)->Θ// tail";
        let tokens = lex(input).unwrap();
        let expected = ["sort", "Θ", "function", "f", "(", "Θ", ")", "->", "Θ", ""];
        assert_eq!(tokens.len(), expected.len());
        for (token, spelling) in tokens.iter().zip(expected) {
            assert_eq!(&input[token.start..token.end], spelling);
        }
        assert_eq!(tokens[7].kind, Kind::Arrow);
        assert_eq!(tokens[9].kind, Kind::End);
    }

    #[test]
    fn distinguishes_arrows_from_equality() {
        let tokens = lex("= x => y -> z").unwrap();
        assert_eq!(tokens[0].kind, Kind::Equal);
        assert_eq!(tokens[2].kind, Kind::BranchArrow);
        assert_eq!(tokens[4].kind, Kind::Arrow);
    }

    #[test]
    fn reports_unexpected_character_offset() {
        assert_eq!(lex("Θ ?"), Err((3, '?')));
        assert_eq!(lex("/"), Err((0, '/')));
        assert_eq!(lex("-"), Err((0, '-')));
    }
}
