use super::parse;

#[test]
fn removed_forms_require_named_specs() {
    for (source, diagnostic) in [
        (
            "theorem t { show true close }",
            "`theorem` declarations have been removed",
        ),
        (
            "theorem { show false }",
            "`theorem` declarations have been removed",
        ),
        ("rule r() { true }", "`rule` declarations have been removed"),
        ("axiom a { true }", "`axiom` declarations have been removed"),
        (
            "spec t {\n    rule r() { true }\n    show true\n}\ntodo t",
            "local `rule` has been removed",
        ),
        (
            "spec t {\n    f: spec r() { true }\n    show true\n}\ntodo t",
            "supplies its own fact label",
        ),
        ("true\nshow false", "expected a declaration or named `spec`"),
        ("spec t { true }", "needs a proof, postulate or todo"),
    ] {
        let error = parse(source).unwrap_err();
        assert!(error.message.contains(diagnostic), "{source}: {error:?}");
    }
}

#[test]
fn measure_spans_preserve_indentation_and_comments() {
    let source = "spec measure(x: Int) { show true }\r\nproof measure {\r\n\tdecreases x rank 1 // note Ω\r\n\tclose\r\n}";
    let document = parse(source).unwrap();
    assert_eq!(
        &source[document.measure_slots["measure"].clone()],
        "decreases x rank 1"
    );
    let source = source.replace("decreases x rank 1 ", "");
    let document = parse(&source).unwrap();
    let slot = document.measure_slots["measure"].clone();
    assert!(slot.is_empty());
    assert_eq!(&source[slot.start..slot.start + 5], "close");
}
