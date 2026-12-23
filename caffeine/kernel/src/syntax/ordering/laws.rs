//! R-ORDER-01. Ordinary declarations and proof working for the Ordering prelude.
//! [LeanIntCompare435] Lean 4.35.0, Init.Data.Int.Compare, `compare_eq_ite_lt`
//! and `compare_eq_eq` / `compare_eq_lt` / `compare_eq_gt`. The local proofs
//! use the same two strict comparisons and prove both directions for each tag.
use crate::syntax::{
    ArithmeticRule, ArithmeticStep, Constructor, Decl, DeclKind, Equation, Expr, Param, Pos, Proof,
    ProofKind, ProofLine, Use,
};

const LESS_FROM_ORDER: &str = "$ordering.LessFromOrder";
const EQUAL_FROM_ORDER: &str = "$ordering.EqualFromOrder";
const GREATER_FROM_ORDER: &str = "$ordering.GreaterFromOrder";
const ORDER_FROM_LESS: &str = "$ordering.OrderFromLess";
const ORDER_FROM_EQUAL: &str = "$ordering.OrderFromEqual";
const ORDER_FROM_GREATER: &str = "$ordering.OrderFromGreater";
const NOT_LESS_FROM_EQUAL: &str = "$ordering.NotLessFromEqual";
const NOT_GREATER_FROM_EQUAL: &str = "$ordering.NotGreaterFromEqual";
const INT_ANTISYMM: &str = "$ordering.IntAntisymm";

/// For Less, Equal and Greater, first tag-to-relation and then relation-to-tag.
pub const LINKS: [&str; 6] = [
    LESS_FROM_ORDER,
    EQUAL_FROM_ORDER,
    GREATER_FROM_ORDER,
    ORDER_FROM_LESS,
    ORDER_FROM_EQUAL,
    ORDER_FROM_GREATER,
];

pub fn declarations() -> Vec<Decl> {
    let mut bundle = vec![
        declaration("Int", DeclKind::Sort),
        function("$int.lt", ["Int", "Int"], "Bool"),
        datatype(),
        function(
            "$ite.Ordering",
            ["Bool", "Ordering", "Ordering"],
            "Ordering",
        ),
        compare_definition(),
    ];
    bundle.extend(strict_links());
    bundle.extend(equal_links());
    bundle
}

fn datatype() -> Decl {
    let constructors = ["Less", "Equal", "Greater"].map(|name| Constructor {
        name: name.into(),
        fields: Vec::new(),
    });
    declaration("Ordering", DeclKind::Data(constructors.into()))
}

fn compare_definition() -> Decl {
    let rhs = Expr::App(
        "$ite".into(),
        vec![
            less(),
            name("Less"),
            Expr::App(
                "$ite".into(),
                vec![greater(), name("Greater"), name("Equal")],
            ),
        ],
    );
    let equation = Equation {
        pos: Pos::default(),
        lhs: compare(),
        rhs,
    };
    declaration(
        "compare",
        DeclKind::Def(parameters(), "Ordering".into(), vec![equation]),
    )
}

fn strict_links() -> [Decl; 4] {
    [
        theorem(
            LESS_FROM_ORDER,
            [("tag", tag("Less"))],
            less(),
            vec![apply("compare_eq")],
        ),
        theorem(
            ORDER_FROM_LESS,
            [("ordered", less())],
            tag("Less"),
            vec![apply("compare_eq")],
        ),
        theorem(
            GREATER_FROM_ORDER,
            [("tag", tag("Greater"))],
            greater(),
            vec![apply("compare_eq")],
        ),
        theorem(
            ORDER_FROM_GREATER,
            [("ordered", greater())],
            tag("Greater"),
            vec![apply("compare_eq"), exclude("excludeLess", less(), "1")],
        ),
    ]
}

fn equal_links() -> [Decl; 5] {
    [
        theorem(
            NOT_LESS_FROM_EQUAL,
            [("tag", tag("Equal"))],
            not(less()),
            vec![apply("compare_eq")],
        ),
        theorem(
            NOT_GREATER_FROM_EQUAL,
            [("tag", tag("Equal"))],
            not(greater()),
            vec![apply("compare_eq")],
        ),
        theorem(
            INT_ANTISYMM,
            [("notLess", not(less())), ("notGreater", not(greater()))],
            equal(),
            vec![arithmetic(
                "same",
                equal(),
                ArithmeticRule::Antisymm("notLess".into(), "notGreater".into()),
            )],
        ),
        theorem(
            EQUAL_FROM_ORDER,
            [("tag", tag("Equal"))],
            equal(),
            vec![
                apply(NOT_LESS_FROM_EQUAL),
                apply(NOT_GREATER_FROM_EQUAL),
                apply(INT_ANTISYMM),
            ],
        ),
        theorem(
            ORDER_FROM_EQUAL,
            [("ordered", equal())],
            tag("Equal"),
            vec![
                apply("compare_eq"),
                exclude("excludeLess", less(), "1"),
                exclude("excludeGreater", greater(), "-1"),
            ],
        ),
    ]
}

fn declaration(name: &str, kind: DeclKind) -> Decl {
    Decl {
        sort_params: Vec::new(),
        pos: Pos::default(),
        name: name.into(),
        kind,
    }
}

fn function<const N: usize>(name: &str, inputs: [&str; N], output: &str) -> Decl {
    declaration(
        name,
        DeclKind::Function(inputs.map(String::from).into(), output.into()),
    )
}

fn parameters() -> Vec<Param> {
    ["a", "b"]
        .map(|name| Param {
            name: name.into(),
            sort: "Int".into(),
        })
        .into()
}

fn name(value: &str) -> Expr {
    Expr::Name(value.into())
}

fn pair() -> Vec<Expr> {
    vec![name("a"), name("b")]
}

fn compare() -> Expr {
    Expr::App("compare".into(), pair())
}

fn less() -> Expr {
    Expr::App("$scalar.lt".into(), pair())
}

fn greater() -> Expr {
    Expr::App("$scalar.lt".into(), vec![name("b"), name("a")])
}

fn equal() -> Expr {
    Expr::Eq(Box::new(name("a")), Box::new(name("b")))
}

fn tag(ctor: &str) -> Expr {
    Expr::Eq(Box::new(compare()), Box::new(name(ctor)))
}

fn not(expr: Expr) -> Expr {
    Expr::Imp(Box::new(expr), Box::new(Expr::False))
}

fn theorem<const N: usize>(
    name: &str,
    requires: [(&str, Expr); N],
    goal: Expr,
    lines: Vec<ProofLine>,
) -> Decl {
    declaration(
        name,
        DeclKind::Theorem {
            params: parameters(),
            requires: requires.map(|(label, fact)| (label.into(), fact)).into(),
            goal,
            proof: Proof {
                pos: Pos::default(),
                kind: ProofKind::Close {
                    lines,
                    complete: true,
                },
            },
        },
    )
}

fn apply(name: &str) -> ProofLine {
    ProofLine::Use(Use {
        pos: Pos::default(),
        name: name.into(),
        args: pair(),
        witnesses: Vec::new(),
    })
}

fn arithmetic(name: &str, conclusion: Expr, rule: ArithmeticRule) -> ProofLine {
    ProofLine::Arithmetic(ArithmeticStep {
        pos: Pos::default(),
        name: name.into(),
        conclusion,
        rule,
    })
}

fn exclude(label: &str, proposition: Expr, weight: &str) -> ProofLine {
    arithmetic(
        label,
        not(proposition),
        ArithmeticRule::Lin(vec![(weight.into(), "ordered".into())]),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_ordering_laws_replay_without_postulates() {
        let mut bundle = declarations();
        // Bypass prefix recognition to inspect the nine ordinary proof reports.
        bundle[0].pos.line = 1;
        let reports = crate::check(&bundle, None).unwrap();
        assert_eq!(reports.len(), 9);
        assert!(reports.iter().all(|report| report.axioms.is_empty()));
        for label in LINKS {
            assert!(reports.iter().any(|report| report.name == label), "{label}");
        }
        assert_eq!(reports[0].direct, ["compare_eq"]);
    }

    #[test]
    fn a_less_tag_cannot_establish_greater() {
        let mut bundle = declarations();
        let decl = bundle
            .iter_mut()
            .find(|decl| decl.name == LESS_FROM_ORDER)
            .unwrap();
        let DeclKind::Theorem { goal, .. } = &mut decl.kind else {
            unreachable!()
        };
        *goal = greater();
        assert!(matches!(
            crate::check_detailed(&bundle, Some(LESS_FROM_ORDER)),
            Err(crate::CheckFailure::Open(open)) if open.theorem == LESS_FROM_ORDER
        ));
    }
}
