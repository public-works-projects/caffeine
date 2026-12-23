#![forbid(unsafe_code)]

use caffeine_front::parser::{Document, parse, tokenize};

fn builtins<'a>(source: &'a str, document: &Document) -> Vec<(&'a str, bool)> {
    tokenize(source)
        .into_iter()
        .filter(|token| matches!(token.text, "Int" | "Bool"))
        .map(|token| {
            assert!(!document.builtin_sort(token.start + 1));
            (token.text, document.builtin_sort(token.start))
        })
        .collect()
}

#[test]
fn sort_references_and_names_with_the_same_spelling_have_distinct_roles() {
    let source = "// ℤ Int and Bool
function Bool(Int) -> Bool
spec test(n: Int) @qid(Bool) {
    constant value: Bool
    show forall b: Bool, k: Int. Bool(k) = value
}
todo test
"
    .replace('\n', "\r\n");
    let document = parse(&source).unwrap();
    assert_eq!(
        builtins(&source, &document),
        [
            ("Bool", false),
            ("Int", true),
            ("Bool", true),
            ("Int", true),
            ("Bool", false),
            ("Bool", true),
            ("Bool", true),
            ("Int", true),
            ("Bool", false),
        ]
    );
    for within_comment in ["Int and", "Bool\r\n"] {
        assert!(!document.builtin_sort(source.find(within_comment).unwrap()));
    }
    assert!(!document.builtin_sort(source.len()));
    assert!(!document.builtin_sort(usize::MAX));
}

#[test]
fn builtin_arguments_are_classified_at_each_level_of_a_sort_tuple() {
    let source = "data Pair[A, B] = Make(A, B, Bool)
function lift[A](A) -> A
spec reflexive[A](a: A) { a = a }
postulate reflexive
spec test(n: Int, p: Pair[Pair[Bool, Int], Int]) { lift[Int](n) = n }
proof test {
    use reflexive[Int](n)
    close
}
";
    let document = parse(source).unwrap();
    assert_eq!(
        builtins(source, &document),
        [
            ("Bool", true),
            ("Int", true),
            ("Bool", true),
            ("Int", true),
            ("Int", true),
            ("Int", true),
            ("Int", true),
        ]
    );
    assert!(!document.builtin_sort(source.find("Pair[Pair").unwrap()));
}

#[test]
fn verified_snapshot_sorts_are_classified_without_rewriting_offsets() {
    let source = "constant seed: Int
predicate p(Int, Bool)
spec {
    (forall n: Int, flag: Bool @qid(Bool). p(n, flag))
    show false
}
";
    let document = parse(source).unwrap();
    assert_eq!(document.snapshot.as_deref(), Some(source));
    assert_eq!(
        builtins(source, &document),
        [
            ("Int", true),
            ("Int", true),
            ("Bool", true),
            ("Int", true),
            ("Bool", true),
            ("Bool", false),
        ]
    );
    assert!(!document.builtin_sort(source.find("false").unwrap()));
}
