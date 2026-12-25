#![forbid(unsafe_code)]
//! The replay record. A separate program checks whole records. These tests
//! fix its form, and that every kind of row gets its steps.
use caffeine_steps::record_source;

fn proof(source: &str) -> Vec<String> {
    let record = record_source(source).unwrap();
    let lines = record.lines().skip_while(|line| !line.starts_with("proof"));
    lines.map(str::to_owned).collect()
}

#[test]
fn a_record_states_the_program_and_each_step() {
    let source = "sort S\nfunction f(S) -> S\npredicate P(S)\n\
        spec next(x: S) { P(x) implies P(f(x)) }\npostulate next\n\
        spec t(y: S) { P(y) implies P(f(y)) }\n\
        proof t {\nassume P(y)\nP(f(y)) by next(y)\nclose\n}\n";
    let expected = "sort S\nfun f S -> S\npred P S\n\
        spec next (x S) : (implies (P x) (P (f x)))\npost next\n\
        spec t (y S) : (implies (P y) (P (f y)))\nproof t\n\
        let P 1\nrow 2 2\nlet f 1\nlet P 3\nlet and 2 -4\n\
        row 2 4\ninst -5 next 1\ndef 5 5\n\
        row 0 -5\ndef 2 5\ndef -4 5\nuse 2\nend 3\n";
    let record = record_source(source).unwrap();
    assert_eq!(record, expected);
}

#[test]
fn only_a_checked_program_has_a_record() {
    let open = "predicate A\nspec t { A }\nproof t {\nclose\n}\n";
    assert!(record_source(open).is_err());
}

#[test]
fn a_case_split_is_written_as_a_cut() {
    let lines = proof(
        "predicate A predicate B\npostulate spec b { A iff (B iff A) }\n\
         spec t { B }\nproof t {\nA iff (B iff A) by b\nB by lem(A)\nclose\n}\n",
    );
    assert!(
        lines.iter().any(|line| line.starts_with("cut ")),
        "{lines:?}"
    );
}

#[test]
fn equality_is_written_step_by_step() {
    let lines = proof(
        "sort S function a -> S function b -> S function c -> S function f(S) -> S\n\
         predicate P(S)\npostulate spec ab { a = b }\npostulate spec bc { b = c }\n\
         postulate spec p { P(f(a)) }\nspec t { P(f(c)) }\nproof t {\n\
         a = b by ab\nb = c by bc\nP(f(a)) by p\nP(f(c)) by P(f(a))\nclose\n}\n",
    );
    for kind in ["chain ", "cong ", "same "] {
        let found = lines.iter().any(|line| line.starts_with(kind));
        assert!(found, "{kind}: {lines:?}");
    }
}

#[test]
fn a_row_is_recorded_under_the_suppositions_it_needs() {
    // `P` does not need `A`, although it is written inside the arm.
    let lines = proof(
        "predicate A predicate P\npostulate spec p { P }\nspec t { P }\n\
         proof t {\nif A {\nP by p\nunrestrict P\n}\nclose\n}\n",
    );
    let rows: Vec<_> = lines.iter().filter(|l| l.starts_with("row ")).collect();
    assert_eq!(rows[1], "row 0 2");
}

// The empty blocks suppose `not C` again. The last line needs the outer one.
#[test]
fn a_repeated_supposition_does_not_hide_the_outer_one() {
    let lines = proof(
        "predicate A\npredicate C\nspec t { C implies C }\nproof t {\ncases {\n\
         not C {\nif A { } else { }\nnot C by lem(A)\n}\nC { }\nelse {\n\
         cases { C { } A { } }\nnot A by C implies not A\n}\n}\nclose\n}\n",
    );
    assert!(!lines.is_empty());
}

#[test]
fn a_supposition_written_the_other_way_is_part_of_the_evidence() {
    let source = "sort S predicate A predicate B\n\
        postulate spec ac(x: S, y: S) { not x = y implies A }\n\
        postulate spec ba { B or A }\n\
        spec t(a: S, b: S) { not false }\nproof t {\n\
        if a = b { } else { A by ac(a, b)\nB or A by ba }\n\
        if not b = a { if B { if not A { false by not a = b } else { } } }\n\
        close\n}\n";
    let record = record_source(source).unwrap();
    assert!(record.contains("end "), "{record}");
}
