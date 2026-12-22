use super::{Kind, LexemeKind, lex, tokenize};
use crate::parser::reserved;
use caffeine_kernel::syntax::Pos;

#[test]
fn unicode_spans_distinguish_bytes_from_scalar_columns() {
    let source = "// 𝔸 é\r\nsort Ä1 -2 $ x🧪)";
    let lexemes = tokenize(source);
    let expected = [
        (LexemeKind::Comment, "// 𝔸 é", 0, 10, 0, 0, 6),
        (LexemeKind::Name, "sort", 12, 16, 1, 0, 4),
        (LexemeKind::Name, "Ä1", 17, 20, 1, 5, 2),
        (LexemeKind::Symbol, "-", 21, 22, 1, 8, 1),
        (LexemeKind::Number, "2", 22, 23, 1, 9, 1),
        (LexemeKind::Invalid, "$", 24, 25, 1, 11, 1),
        (LexemeKind::Name, "x", 26, 27, 1, 13, 1),
        (LexemeKind::Invalid, "🧪", 27, 31, 1, 14, 1),
        (LexemeKind::Symbol, ")", 31, 32, 1, 15, 1),
    ];
    assert_eq!(lexemes.len(), expected.len());
    for (item, (kind, text, start, end, line, column, length)) in lexemes.iter().zip(expected) {
        assert_eq!(item.kind, kind);
        assert_eq!(item.text, text);
        assert_eq!((item.start, item.end), (start, end));
        assert_eq!(&source[item.start..item.end], text);
        assert_eq!(
            (item.line, item.column, item.length),
            (line, column, length)
        );
    }
    assert_eq!(
        lex(source).unwrap_err().pos,
        Pos {
            line: 2,
            column: 12
        }
    );
}

#[test]
fn quotes_recover_at_line_boundaries_and_operators_stay_whole() {
    let source = "#q \"a\\\"b\" \"open\r\n𝔸! -> - <= != * // c\rv";
    let found: Vec<_> = tokenize(source)
        .into_iter()
        .map(|item| (item.kind, item.text, item.line, item.column))
        .collect();
    assert_eq!(
        found,
        [
            (LexemeKind::Attribute, "#q", 0, 0),
            (LexemeKind::Attribute, "\"a\\\"b\"", 0, 3),
            (LexemeKind::Invalid, "\"open", 0, 10),
            (LexemeKind::Name, "𝔸!", 1, 0),
            (LexemeKind::Symbol, "->", 1, 3),
            (LexemeKind::Symbol, "-", 1, 6),
            (LexemeKind::Symbol, "<=", 1, 8),
            (LexemeKind::Symbol, "!=", 1, 11),
            (LexemeKind::Symbol, "*", 1, 14),
            (LexemeKind::Comment, "// c", 1, 16),
            (LexemeKind::Name, "v", 2, 0),
        ]
    );
    let error = lex(source).unwrap_err();
    assert_eq!(
        error.pos,
        Pos {
            line: 1,
            column: 11
        }
    );
    assert_eq!(error.message, "unterminated quoted annotation");
}

#[test]
fn strict_tokens_share_the_same_boundaries_and_keep_layout() {
    let source = "// lead 😀\r\n\tα!0 -2 @qid(\"a\\\\b\") // note\r\n  // only";
    let editor: Vec<_> = tokenize(source)
        .into_iter()
        .filter(|token| token.kind != LexemeKind::Comment)
        .collect();
    let strict = lex(source).unwrap();
    let (end, tokens) = strict.split_last().unwrap();
    assert_eq!(tokens.len(), editor.len());
    for (strict, editor) in tokens.iter().zip(editor) {
        assert_eq!(strict.text(source), editor.text);
        assert_eq!((strict.start, strict.end), (editor.start, editor.end));
        assert_eq!(strict.pos.line, editor.line + 1);
        assert_eq!(strict.pos.column, editor.column + 1);
        assert_eq!(strict.indent, 1);
    }
    assert_eq!(end.kind, Kind::End);
    assert_eq!(
        end.pos,
        Pos {
            line: 3,
            column: 10
        }
    );
    assert_eq!(end.indent, 0);
}

#[test]
fn public_reserved_words_match_source_names() {
    assert!(reserved("close"));
    assert!(reserved("match"));
    assert!(reserved("cases"));
    assert!(reserved("false"));
    assert!(!reserved("Close"));
    assert!(!reserved("x!0"));
    assert_eq!(
        crate::parser::parse("sort close").unwrap_err().pos,
        Pos { line: 1, column: 6 }
    );
    assert!(crate::parser::parse("sort x!0").is_ok());
}
