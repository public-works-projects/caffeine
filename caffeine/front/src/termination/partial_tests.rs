use super::partial;
use crate::parser::parse;

#[test]
fn clause_coverage_uses_the_entire_applied_sort_and_reports_bare_constructors() {
    for (nullary, missing) in [
        ("Nil[List[Int]]", false),
        ("Nil[List[Bool]]", true),
        ("Nil", true),
    ] {
        let doc = parse(&format!(
            "data List[A] = Nil | Cons(A, List[A])
def n(xs: List[List[Int]]) -> Int {{
    n(Cons[List[Int]](a, rest)) = 1
    n({nullary}) = 0
}}
"
        ))
        .unwrap();
        let problems: Vec<_> = partial(&doc).collect();
        if missing {
            assert_eq!(problems, [("n", vec!["Nil"])]);
        } else {
            assert!(problems.is_empty());
        }
    }
}
