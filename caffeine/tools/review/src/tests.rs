use super::*;

fn spans(name: &str, source: &[u8]) -> Vec<(usize, usize)> {
    let mut found = vec![];
    functions(Path::new(name), source, &mut found).unwrap();
    let found = found.into_iter();
    found.map(|span| (span.line, span.length)).collect()
}

fn file(name: &str, source: &[u8]) -> Vec<(&'static Limits, usize)> {
    let mut found = vec![];
    measure(Path::new(name), source, &mut found).unwrap();
    let found = found.into_iter();
    found.map(|span| (span.limits, span.length)).collect()
}

#[test]
fn each_limit_begins_where_it_should() {
    for limits in [&SOURCE, &FUNCTION, &TRUSTED] {
        assert_eq!(limits.classify(limits.review), "review");
        assert_eq!(limits.classify(limits.maximum), "review");
        assert_eq!(limits.classify(limits.maximum + 1), "error");
        assert_eq!(limits.classify(limits.target - 1), "ok");
    }
    assert_eq!(SOURCE.classify(300), "ok");
    assert_eq!(SOURCE.classify(301), "above target");
    assert_eq!(FUNCTION.classify(40), "ok");
    assert_eq!(FUNCTION.classify(59), "above target");
}

#[test]
fn a_file_has_as_many_lines_as_one_sees() {
    for (source, length) in [(&b""[..], 0), (b"a", 1), (b"a\r\n", 1), (b"a\n\n", 2)] {
        assert_eq!(file("test.caf", source), [(&SOURCE, length)]);
    }
    for name in ["proofs", "limbs"] {
        let path = format!("caffeine/trusted/{name}/src/lib.rs");
        assert_eq!(file(&path, b""), [(&TRUSTED, 0)]);
    }
}

#[test]
fn only_a_binary_font_is_not_measured() {
    for (name, sign) in [("a.otf", &b"OTTO"[..]), ("a.ttf", b"\0\x01\0\0")] {
        let binary = [sign, &b"\0\n".repeat(700)].concat();
        assert_eq!(file(name, &binary), []);
        assert_eq!(file("LICENSE.txt", &binary), [(&SOURCE, 700)]);
        let text = [&b"OTTO"[..], &b"line\n".repeat(700)].concat();
        assert_eq!(file(name, &text), [(&SOURCE, 700)]);
    }
}

#[test]
fn every_language_shows_its_functions() {
    let rust = br#"impl X {
    pub fn f(
        &self,
    ) {
        let _ = "}"; // }
        let _ = || {
            1
        };
    }
}
"#;
    assert_eq!(spans("a.rs", rust), [(2, 8), (6, 3)]);
    for (name, source) in [
        ("a.js", "function f() {\n return 1;\n}"),
        ("a.js", "function* g() {\n yield 1;\n}"),
        ("a.js", "const h = function* () {\n yield 2;\n}"),
        ("a.js", "class C { f() {\n return 1;\n} }"),
        ("a.js", "const f = () => {\n return 1;\n}"),
        ("a.cpp", "void f() {\n/* } */\n}\n"),
        ("a.h", "class C { void f() {\n\n} };"),
        ("a.sh", "f() {\n echo \"}\"\n}"),
        ("a.py", "def f():\n    # comment\n    pass"),
        ("a.py", "value = lambda: (\n    1\n)"),
        ("a.cpp", "auto f = [] {\n    return 1;\n};"),
    ] {
        assert_eq!(spans(name, source.as_bytes()), [(1, 3)], "{source}");
    }
}

#[test]
fn a_file_that_cannot_be_parsed_is_an_error() {
    assert!(functions(Path::new("a.rs"), b"fn f() {", &mut vec![]).is_err());
}

#[test]
fn one_line_too_many_fails() {
    let folder = env::temp_dir().join(format!("caffeine-review-{}", std::process::id()));
    fs::create_dir(&folder).unwrap();
    let paths = BTreeSet::from([PathBuf::from("example.rs")]);
    let good = |source: String| {
        fs::write(folder.join("example.rs"), source).unwrap();
        check(&folder, &paths, &mut io::sink()).unwrap()
    };
    let function = |size: usize| format!("fn f() {{\n{}}}", "\n".repeat(size - 2));
    assert!(good(function(100)));
    assert!(!good(function(101)));
    assert!(good("// line\n".repeat(600)));
    assert!(!good("// line\n".repeat(601)));
    fs::remove_dir_all(&folder).unwrap();
}
