//! The interface's reader of the Steps checker's reply, built here because
//! the interface itself builds only for the browser. The reader is the
//! interface's own file, and the checker's own replies are put to it.

#[allow(dead_code)]
#[path = "../../ui/src/focus.rs"]
mod focus;

#[allow(dead_code)]
#[path = "../../ui/src/reply.rs"]
mod reply;

#[allow(dead_code)]
#[path = "../../ui/src/steps.rs"]
mod steps;

use focus::Span;
use reply::Form;
use steps::{Remark, Reply, Row, Status};

const TWICE: &str = include_str!("../../../examples/steps/twice.caf");
const FIRST: &str = "    P(f(a)) by step(a)\n";
const SECOND: &str = "    P(f(f(a))) by step(f(a))\n";

/// The rows of a tree without what is said of each on request.
fn plain(tree: &steps::Tree) -> Vec<Row<'_>> {
    let rows = tree.detailed("").into_iter();
    rows.map(|(row, _)| row).collect()
}

fn read(source: &str, offset: usize) -> Reply {
    Reply::parse(&caffeine_steps::check_source(source, offset)).unwrap()
}

/// The reply with the cursor at the end of the first occurrence of `line`.
fn after(source: &str, line: &str) -> Reply {
    read(source, source.find(line).unwrap() + line.len())
}

fn text(source: &str, span: Span) -> &str {
    &source[span.start..span.end]
}

/// A line sees the facts coming into it, and its own at its end.
#[test]
fn the_facts_grow_line_by_line() {
    let lines = [
        "assume P(a)",
        "P(f(a)) by step(a)",
        "P(f(f(a))) by step(f(a))",
        "close",
    ];
    let facts = |reply: Reply| -> Vec<String> {
        let scope = reply.scope.unwrap();
        assert_eq!(scope.spec, "twice");
        assert_eq!(scope.parameters[0].written(), "a: A");
        assert_eq!(text(TWICE, scope.parameters[0].span.unwrap()), "a");
        let rows = plain(scope.tree.as_ref().unwrap()).into_iter();
        let facts = rows.filter_map(|row| match row {
            Row::Fact(_, formula, _) => Some(formula.to_owned()),
            _ => None,
        });
        facts.collect()
    };
    // What is assumed is a supposition, not a fact got from one.
    for (count, line) in lines.iter().enumerate() {
        let inside = read(TWICE, TWICE.find(line).unwrap() + 1);
        assert_eq!(
            facts(inside).len(),
            count.saturating_sub(1),
            "inside `{line}`"
        );
    }
    assert_eq!(
        facts(after(TWICE, "by step(f(a))")),
        ["P(f(a))", "P(f(f(a)))"]
    );
}

#[test]
fn a_checked_text_lists_its_proofs_and_what_they_assume() {
    let reply = read(TWICE, 0);
    assert_eq!(reply.status(), Status::Checked);
    assert!(reply.error.is_none() && reply.scope.is_none());
    let spec = &reply.specs[0];
    assert_eq!(spec.heading(), "twice(a: A)");
    assert_eq!(spec.statement, "P(a) implies P(f(f(a)))");
    assert!(text(TWICE, spec.spec_span.unwrap()).starts_with("spec twice(a: A)"));
    assert_eq!(
        reply.by_form(&spec.postulates),
        [(Form::Inline, vec!["step"])]
    );
    assert_eq!(
        reply.by_form(&reply.postulates),
        [(Form::Inline, vec!["step"])]
    );
    let whole = "postulate spec step(x: A) { P(x) implies P(f(x)) }\n";
    let apart = "spec step(x: A) { P(x) implies P(f(x)) }\npostulate step\n";
    let apart = TWICE.replace(whole, apart);
    let reply = read(&apart, 0);
    assert_eq!(
        reply.by_form(&reply.postulates),
        [(Form::Separate, vec!["step"])],
        "{reply:?}"
    );
}

/// The three ways the trial breaks the proof, and what is said where.
#[test]
fn a_broken_proof_says_what_is_wrong_and_where() {
    let missing = TWICE.replace(FIRST, "");
    let reply = read(&missing, 0);
    let error = reply.error.clone().unwrap();
    assert_eq!(error.message, "step(f(a)) needs P(f(a))");
    assert!(SECOND.contains(text(&missing, error.span)), "{error:?}");
    assert!(reply.status() == Status::Open && reply.specs.is_empty());

    let wrong = TWICE.replace(FIRST, "    P(a) by step(a)\n");
    let error = read(&wrong, 0).error.unwrap();
    assert_eq!(
        error.message,
        "P(a) is already in scope. step(a) plays no part in reaching it."
    );
    assert!(
        "P(a) by step(a)".contains(text(&wrong, error.span)),
        "{error:?}"
    );

    let short = TWICE.replace(SECOND, "");
    let reply = read(&short, 0);
    let error = reply.error.clone().unwrap();
    assert_eq!(error.message, "Still need P(f(f(a))) before close");
    assert_eq!(text(&short, error.span), "close");
}

#[test]
fn what_steps_does_not_read_is_not_a_rejection() {
    let old = include_str!("../../../examples/twice.caf");
    let reply = read(old, 0);
    assert_eq!(reply.status(), Status::Unsupported);
    assert_eq!(
        Status::Unsupported.headline(),
        "Steps has not checked this text"
    );
}

#[test]
fn a_reply_of_another_checker_is_not_read_as_steps() {
    let other = r#"{"checker":"default","checked":true,"status":"checked","error":null}"#;
    assert!(Reply::parse(other).is_err());
    assert!(Reply::parse(r#"{"checked":true,"status":"checked"}"#).is_err());
}

/// A tree of suppositions written by hand in the shape the checker
/// sends. The implication at the root was opened by the supposition
/// P(a), so it is not drawn: under P(a) are the Q(a) it opens and the
/// goal R(a).
#[test]
fn a_tree_of_suppositions_is_read_into_its_rows() {
    let fixture = include_str!("fixtures/steps_tree.json");
    let scope = Reply::parse(fixture).unwrap().scope.unwrap();
    let line = Span {
        start: 130,
        end: 154,
    };
    let goal = Some(Span {
        start: 90,
        end: 107,
    });
    let drawn = [
        Row::Supposition(0, "P(a)", Some(line)),
        Row::Goal(1, "R(a)", false, goal),
        Row::Fact(1, "Q(a)", line),
    ];
    assert_eq!(plain(scope.tree.as_ref().unwrap()), drawn);
    // An implication nothing opened is a row at the root.
    let kept = fixture.replace(r#""folded_into": [2],"#, "");
    let scope = Reply::parse(&kept).unwrap().scope.unwrap();
    let rows = plain(scope.tree.as_ref().unwrap());
    assert_eq!(rows[0], Row::Fact(0, "P(a) implies Q(a)", line));
    assert_eq!(rows.len(), 4);
}

/// A folded supposition is left out with all under it; a goal without a
/// span leads nowhere; a tree with nothing in it draws nothing; and a
/// reply without a tree has none.
#[test]
fn a_tree_is_read_leniently() {
    let fixture = include_str!("fixtures/steps_tree.json");
    let folded = fixture.replace(
        r#""assumption": 1, "span": { "start": 130, "end": 154 }, "folded": false"#,
        r#""assumption": 1, "folded": true"#,
    );
    assert_ne!(folded, fixture);
    let scope = Reply::parse(&folded).unwrap().scope.unwrap();
    assert!(plain(&scope.tree.unwrap()).is_empty());
    let nowhere = fixture.replace(
        r#""span": { "start": 90, "end": 107 }, "witnesses""#,
        r#""witnesses""#,
    );
    assert_ne!(nowhere, fixture);
    let scope = Reply::parse(&nowhere).unwrap().scope.unwrap();
    let rows = plain(scope.tree.as_ref().unwrap());
    // With no place in the text it comes last under its supposition.
    assert_eq!(rows.last(), Some(&Row::Goal(1, "R(a)", false, None)));
    let bare = r#"{"checker":"steps","checked":false,"status":"open","scope":{"spec":"s","span":{"start":0,"end":1},"goal":null,"tree":{}}}"#;
    let scope = Reply::parse(bare).unwrap().scope.unwrap();
    assert!(plain(&scope.tree.unwrap()).is_empty());
}

/// The checker's own tree for a proof of two branches: one line gives
/// R(a) under each supposition, a row in each, both of the same line.
#[test]
fn one_line_is_a_row_under_each_supposition_it_serves() {
    let source = include_str!("../../../examples/steps/branches.caf");
    let scope = read(source, source.find("close").unwrap()).scope.unwrap();
    let at = |text: &str| {
        let start = source.find(text).unwrap();
        Span {
            start,
            end: start + text.len(),
        }
    };
    let rows = plain(scope.tree.as_ref().unwrap());
    let line = at("R(a) by finish(a)");
    let shown: Vec<String> = rows
        .iter()
        .map(|row| match row {
            Row::Supposition(depth, formula, _) => format!("{depth} suppose {formula}"),
            Row::Fact(depth, formula, _) => format!("{depth} fact {formula}"),
            Row::Goal(depth, formula, met, _) => format!("{depth} goal {formula} met {met}"),
        })
        .collect();
    let drawn = [
        "0 suppose P(a)",
        "1 fact R(a)",
        "0 suppose Q(a)",
        "1 fact R(a)",
    ];
    assert_eq!(shown, drawn);
    assert_eq!(
        rows[0],
        Row::Supposition(0, "P(a)", Some(at("assume P(a)")))
    );
    assert_eq!(rows[1], Row::Fact(1, "R(a)", line));
    assert_eq!(rows[3], Row::Fact(1, "R(a)", line));
}

/// The rows of the tree at an offset, as the pane draws them.
fn tree(source: &str, offset: usize) -> Vec<String> {
    let scope = read(source, offset).scope.unwrap();
    let rows = plain(scope.tree.as_ref().unwrap());
    let shown = rows.iter().map(|row| match row {
        Row::Supposition(depth, formula, _) => format!("{depth} suppose {formula}"),
        Row::Fact(depth, formula, _) => format!("{depth} fact {formula}"),
        Row::Goal(depth, formula, met, _) => format!("{depth} goal {formula} met {met}"),
    });
    shown.collect()
}

/// Formulas with `not` are rows as the checker gives them, and a use
/// the author did not write is no row.
#[test]
fn the_tree_has_only_what_was_written() {
    let clauses = include_str!("../../../examples/steps/clauses.caf");
    let never = clauses.find("close").unwrap();
    assert_eq!(tree(clauses, never), ["0 fact not (P(a) and Q(a))"]);
    let hidden = clauses.rfind("close").unwrap();
    let hidden = tree(clauses, hidden);
    let lifting = include_str!("../../../examples/steps/lifting.caf");
    let lifting = tree(lifting, lifting.find("close").unwrap());
    // The checked use of Q(a) is no row, and the goal is met under P(a).
    assert_eq!(
        hidden,
        ["0 fact not P(a) or Q(a)", "0 suppose P(a)", "1 fact R(a)"]
    );
    // What the supposition holds stays under it: the author writes the
    // step that has Q() at the root, and without it R() is still needed.
    let drawn = [
        "0 suppose P",
        "1 fact Q",
        "0 fact P",
        "0 fact Q",
        "0 fact R",
    ];
    assert_eq!(lifting, drawn);
    let open = include_str!("../../../examples/steps/lifting.open.caf");
    let open = tree(open, open.find("close").unwrap());
    // The rows are in the order of the text, a supposition where its
    // `assume` is and the facts written after it at the root below it.
    let dead = include_str!("../../../examples/steps/dead.caf");
    let dead = tree(dead, dead.find("    close").unwrap() + 4);
    let drawn = ["0 goal R met false", "0 suppose P", "1 fact Q", "1 fact R"];
    assert_eq!(open, drawn);
    let drawn = [
        "0 fact A(a) or B(a)",
        "0 suppose A(a)",
        "1 fact X(a)",
        "1 fact not X(a)",
        "1 fact false",
        "0 fact B(a)",
        "0 fact C(a)",
    ];
    assert_eq!(dead, drawn);
}

/// Lines that cite a partner, or a result standing under both sides,
/// are rows like any other: what the reply says of how they were read
/// is not drawn.
#[test]
fn partner_and_cover_lines_are_plain_rows() {
    let partners = include_str!("../../../examples/steps/partners.caf");
    let partners = tree(partners, partners.find("    close").unwrap() + 4);
    let routing = include_str!("../../../examples/steps/routing.caf");
    let routing = tree(routing, routing.find("    close").unwrap() + 4);
    let drawn = [
        "0 suppose a = b and not Q(b)",
        "1 fact a = b",
        "1 fact not Q(b)",
        "1 fact P(b)",
        "1 fact Q(b)",
        "1 fact false",
        "0 fact P(a)",
        "0 fact P(b) implies Q(b)",
    ];
    assert_eq!(partners, drawn);
    let drawn = [
        "0 suppose Urgent(x)",
        "1 fact Routed(x)",
        "0 suppose not Urgent(x)",
        "1 fact Routed(x)",
        "0 fact Routed(x)",
    ];
    assert_eq!(routing, drawn);
}

/// Suppositions inside suppositions are set in a step further each, and
/// each fact is a row once, under the path it was written on.
#[test]
fn nested_suppositions_are_set_in_by_their_depth() {
    let twop = include_str!("../../../examples/steps/twop.caf");
    let twop = tree(twop, twop.find("    close").unwrap() + 4);
    let chains = include_str!("../../../examples/steps/chains.caf");
    let chains = tree(chains, chains.find("    close").unwrap() + 4);
    // The goal under Q(a) and P(a) is met by the R(a) written on the
    // other path: no fact beside it is its row, so it is drawn, as met.
    let drawn = [
        "0 suppose P(a)",
        "1 fact X(a)",
        "1 suppose Q(a)",
        "2 fact R(a)",
        "0 suppose Q(a)",
        "1 suppose P(a)",
        "2 goal R(a) met true",
    ];
    assert_eq!(twop, drawn);
    let drawn = [
        "0 suppose P(a)",
        "1 fact X(a)",
        "1 suppose Q(a)",
        "2 fact R(a)",
        "2 fact P(a) implies R(a)",
        "0 suppose Q(a)",
        "1 fact P(a) implies R(a)",
    ];
    assert_eq!(chains, drawn);
}

/// What an `allow` offers is listed from its line on, each name with the
/// span of the `allow`; and an `allow` of what is not there is said to
/// be wrong apart from the proof's own state.
#[test]
fn an_allow_is_listed_where_it_is_in_force() {
    let source = include_str!("../../../examples/steps/twice.open.caf");
    let line = source.find("allow step").unwrap();
    let before = read(source, line).scope.unwrap();
    assert!(before.allows.is_empty());
    let reply = read(source, source.find("close").unwrap());
    assert!(reply.offer_error.is_none() && reply.ask_finder());
    let allows = reply.scope.unwrap().allows;
    assert_eq!(allows.len(), 1);
    let span = Span {
        start: line,
        end: line + "allow step".len(),
    };
    assert_eq!((allows[0].name.as_str(), allows[0].span), ("step", span));
    let wrong = source.replace("allow step", "allow stop");
    let reply = read(&wrong, wrong.find("close").unwrap());
    let offer = reply.offer_error.as_ref().unwrap();
    assert!(!reply.ask_finder() && !offer.message.is_empty());
    assert_eq!(offer.span.start, line);
}

/// The words of a Steps proof are keywords in Steps' own tokens, which
/// are the ones the source is coloured by.
#[test]
fn the_words_of_a_steps_proof_are_keywords_in_its_own_tokens() {
    let keywords = |source: &str| -> Vec<String> {
        let reply: serde_json::Value =
            serde_json::from_str(&caffeine_steps::tokens_json(source)).unwrap();
        let tokens = reply["tokens"].as_array().unwrap().iter();
        tokens
            .filter(|token| token["kind"] == "keyword")
            .map(|token| {
                let line = source.lines().nth(token["line"].as_u64().unwrap() as usize);
                let line: Vec<char> = line.unwrap().chars().collect();
                let from = token["start"].as_u64().unwrap() as usize;
                let to = from + token["length"].as_u64().unwrap() as usize;
                line[from..to].iter().collect()
            })
            .collect()
    };
    let open = include_str!("../../../examples/steps/twice.open.caf");
    let found = keywords(open);
    for word in [
        "postulate",
        "spec",
        "proof",
        "allow",
        "assume",
        "close",
        "implies",
    ] {
        assert!(
            found.iter().any(|found| found == word),
            "{word} in {found:?}"
        );
    }
    let found = keywords(TWICE);
    assert_eq!(
        found.iter().filter(|word| *word == "by").count(),
        2,
        "{found:?}"
    );
    // The words Steps keeps for itself though no example has them yet.
    let kept = open.replace("    close\n", "    if else\n    close\n");
    let found = keywords(&kept);
    for word in ["if", "else", "close"] {
        assert!(
            found.iter().any(|found| found == word),
            "{word} in {found:?}"
        );
    }
}

const WIDE: &str = "predicate S()
predicate W()
predicate X()
predicate Y()
postulate spec r1() { (S() and W()) implies X() }
postulate spec r2() { (S() and W()) implies Y() }
postulate spec r3() { not (X() and Y()) }
postulate spec r4() { W() }
spec t { not S() }
proof t {
  (S() and W()) implies X() by r1()
  (S() and W()) implies Y() by r2()
  not (X() and Y()) by r3()
  W() by r4()
  not S() by not (X() and Y())
  W() by W()
  close
}
";

/// A line the checker read widely says what it follows from and what
/// else it used, and its row leads to each of those lines; a line got
/// by a rule names the rule; and a remark of the checker's is on the
/// row of its line, with the place of what it is about.
#[test]
fn a_fact_says_what_it_follows_from_and_carries_its_remarks() {
    let scope = read(WIDE, WIDE.rfind("close").unwrap()).scope.unwrap();
    let rows = scope.tree.as_ref().unwrap().detailed(WIDE);
    let of = |formula: &str, nth: usize| {
        let found = rows
            .iter()
            .filter(|row| matches!(row.0, Row::Fact(_, f, _) if f == formula));
        found.clone().nth(nth).unwrap().1.clone().unwrap()
    };
    let wide = of("not S", 0);
    assert_eq!(
        wide.how,
        "follows from not (X() and Y()) · with S and W implies X, S and W implies Y, W"
    );
    let from: Vec<&str> = wide.from.iter().map(|span| text(WIDE, *span)).collect();
    let lines = [
        "not (X() and Y()) by r3()",
        "(S() and W()) implies X() by r1()",
        "(S() and W()) implies Y() by r2()",
        "W() by r4()",
    ];
    assert_eq!(from, lines);
    assert!(wide.remarks.is_empty());
    assert_eq!(of("W", 0).how, "got by the rule r4()");
    let again = of("W", 1);
    assert_eq!(again.how, "follows from W()");
    let [
        Remark {
            warning,
            message,
            about,
        },
    ] = &again.remarks[..]
    else {
        panic!("{again:?}");
    };
    assert!(!warning);
    assert_eq!(*message, "W is already in scope");
    assert_eq!(text(WIDE, about[0]), "W() by r4()");
}

/// A line that goes by cases over suppositions says the cases as the line
/// has them, with every row it used; one read widely says what it cites,
/// and `lem` and `lnc` read widely say the rows they used too, under the
/// names the line has.
#[test]
fn a_line_by_cases_says_its_cases_and_the_rows_it_used() {
    let how = |source: &str, formula: &str| {
        let scope = read(source, source.rfind("close").unwrap()).scope.unwrap();
        let rows = scope.tree.as_ref().unwrap().detailed(source);
        let found = rows.iter().rev();
        let mut found = found.filter(|row| matches!(row.0, Row::Fact(_, f, _) if f == formula));
        found.next().unwrap().1.clone().unwrap().how
    };
    let head = "predicate A()\npredicate B()\npredicate C()\n\
                postulate spec r0() { A() implies C() }\n\
                postulate spec r1() { (not A() and B()) implies C() }\n\
                postulate spec r2() { (not A() and not B()) implies C() }\n\
                postulate spec q() { not A() implies C() }\nspec t { C() }\nproof t {\n";
    let cases = format!(
        "{head}  A() implies C() by r0()\n  (not A() and B()) implies C() by r1()\n  \
         (not A() and not B()) implies C() by r2()\n  \
         C() by A() or (not A() and B()) or (not A() and not B())\n  close\n}}\n"
    );
    assert_eq!(
        how(&cases, "C"),
        "follows from A implies C, not A and B implies C, not A and not B implies C \
         (written: by A() or (not A() and B()) or (not A() and not B()))"
    );
    let routing = include_str!("../../../examples/steps/routing.caf");
    assert_eq!(
        how(routing, "Routed(x)"),
        "by cases on lem(Urgent(x)) · with Routed(x), Urgent(x), Routed(x), not Urgent(x)"
    );
    let lem = format!(
        "{head}  A() implies C() by r0()\n  not A() implies C() by q()\n  \
         C() by lem(A())\n  close\n}}\n"
    );
    assert_eq!(
        how(&lem, "C"),
        "follows from A implies C, not A implies C (written: by lem(A()))"
    ); // What is cited is no row: the rows used are named, and the reason as typed.
    let lnc = "predicate B()\npredicate X()\npostulate spec r1() { B() implies X() }\n\
               postulate spec r2() { B() implies not X() }\nspec t { not B() }\nproof t {\n  \
               B() implies X() by r1()\n  B() implies not X() by r2()\n  \
               not B() by lnc(  X() )\n  close\n}\n";
    assert_eq!(
        how(lnc, "not B"),
        "follows from B implies X, B implies not X (written: by lnc( X() ))"
    );
}

/// A fact that came with a supposition says the supposition it holds
/// under, and what else it came from.
#[test]
fn a_fact_opened_by_a_supposition_says_what_it_holds_under() {
    let source = include_str!("../../../examples/steps/dead.caf");
    let scope = read(source, source.rfind("close").unwrap()).scope.unwrap();
    let rows = scope.tree.as_ref().unwrap().detailed(source);
    let mut found = rows.iter();
    let found = found.find(|row| matches!(row.0, Row::Fact(_, "X(a)", _)));
    assert_eq!(
        found.unwrap().1.as_ref().unwrap().how,
        "holds under A(a) · with A(a) implies X(a)"
    );
}

/// A name with no inputs may be written bare. The language's tokens give
/// it the kind its other spelling has, where it is declared and where it
/// is used, and a fact says its reason as the line spells it.
#[test]
fn a_bare_name_is_coloured_and_cited_as_its_other_spelling_is() {
    let source = "predicate P\npredicate Q()\npostulate spec seed { P }\n\
                  postulate spec pq { P() implies Q }\nspec t { Q() }\nproof t {\n \
                  P by seed\n P implies Q() by pq()\n Q by P()\n close\n}\n";
    let reply: serde_json::Value =
        serde_json::from_str(&caffeine_steps::tokens_json(source)).unwrap();
    assert_eq!(reply["resolved"], true);
    let kinds = |word: &str| -> Vec<String> {
        let tokens = reply["tokens"].as_array().unwrap().iter();
        let of = tokens.filter(|token| {
            let line = source.lines().nth(token["line"].as_u64().unwrap() as usize);
            let line: Vec<char> = line.unwrap().chars().collect();
            let from = token["start"].as_u64().unwrap() as usize;
            let to = from + token["length"].as_u64().unwrap() as usize;
            line[from..to].iter().collect::<String>() == word
        });
        of.map(|token| token["kind"].as_str().unwrap().to_owned())
            .collect()
    };
    assert_eq!(kinds("P"), ["function"; 6]);
    assert_eq!(kinds("Q"), ["function"; 5]);
    assert_eq!(kinds("seed"), ["spec"; 2]);
    assert_eq!(kinds("pq"), ["spec"; 2]);

    let reply = read(source, source.rfind("close").unwrap());
    assert_eq!(reply.status(), Status::Checked);
    assert_eq!(reply.specs[0].heading(), "t");
    let scope = reply.scope.unwrap();
    let rows = scope.tree.as_ref().unwrap().detailed(source);
    let hows: Vec<&str> = (rows.iter())
        .filter_map(|row| row.1.as_ref().map(|detail| detail.how.as_str()))
        .collect();
    assert_eq!(
        hows,
        [
            "got by the rule seed",
            "got by the rule pq()",
            "follows from P() · with P implies Q"
        ]
    );
}

const THREE: &str = "predicate P
predicate Q
predicate R
postulate spec pr { P implies R }
postulate spec q { Q }
postulate spec a3 { (not P and Q) implies R }
postulate spec b3 { (not P and not Q) implies R }
spec t { R }
proof t {
 P implies R by pr
 (not P and Q) implies R by a3
 (not P and not Q) implies R by b3
 cases {
  P { R by P }
  Q { R by Q }
  else { R by not Q }
 }
 R by P or (not P and Q) or (not P and not Q)
 close
}
";

/// An arm of a block is a supposition: its row has all it supposes, an
/// `else` what it supposes and not the word, and it leads to its heading.
/// The cursor between an arm's braces is in that arm.
#[test]
fn an_arm_is_a_supposition_with_all_it_supposes() {
    let close = THREE.rfind("close").unwrap();
    // The first arm opens `P implies R`, which is then its R and no row
    // of its own, as under an `assume`.
    let drawn = [
        "0 fact not P and Q implies R",
        "0 fact not P and not Q implies R",
        "0 suppose P",
        "1 fact R",
        "1 fact R",
        "0 suppose Q",
        "1 fact R",
        "0 suppose else",
        "1 fact R",
        "0 fact R",
        "0 fact R",
    ];
    assert_eq!(tree(THREE, close), drawn);
    let scope = read(THREE, close).scope.unwrap();
    let tree = scope.tree.as_ref().unwrap();
    let rows = tree.detailed(THREE);
    let arms: Vec<(&str, &str)> = (rows.iter())
        .filter_map(|(row, detail)| match row {
            Row::Supposition(_, _, Some(at)) => {
                let body = detail.as_ref().unwrap().arm.unwrap();
                Some((text(THREE, *at), text(THREE, body)))
            }
            _ => None,
        })
        .collect();
    assert_eq!(
        arms,
        [
            ("P", "{ R by P }"),
            ("Q", "{ R by Q }"),
            ("else", "{ R by not Q }")
        ]
    );
    let inside = THREE.find("R by Q").unwrap();
    assert_eq!(
        tree.arm_at(inside).map(|arm| text(THREE, arm)),
        Some("{ R by Q }")
    );
    assert_eq!(tree.arm_at(close), None);
}

/// With the cursor after a fact in an arm, the fact says the braces hold
/// it; an arm with nothing of its own yet says so; and the words of a
/// block are keywords in the language's tokens.
#[test]
fn a_fact_in_an_arm_is_held_and_an_arm_that_adds_nothing_is_gray() {
    let source = "predicate P\npredicate Q\npostulate spec q { Q }\nspec t { Q }\n\
                  proof t {\n if P {\n  Q by q\n  unrestrict Q\n } else {\n }\n close\n}\n";
    let at = |offset: usize| {
        let scope = read(source, offset).scope.unwrap();
        let rows = scope.tree.as_ref().unwrap().detailed(source);
        let said = rows.into_iter().map(|(row, detail)| {
            let detail = detail.unwrap_or_default();
            let formula = match row {
                Row::Supposition(_, formula, _)
                | Row::Fact(_, formula, _)
                | Row::Goal(_, formula, _, _) => formula.to_owned(),
            };
            (formula, detail.held, detail.gray, detail.how)
        });
        said.collect::<Vec<_>>()
    };
    let before = at(source.find("unrestrict").unwrap());
    assert!(before.contains(&("Q".to_owned(), true, false, "got by the rule q".to_owned())));
    let after = at(source.rfind("close").unwrap());
    let lifted = "lifted out of its braces by unrestrict".to_owned();
    assert!(after.contains(&("Q".to_owned(), false, false, lifted)));
    let other = "the branch else: not P".to_owned();
    assert!(
        after.contains(&("else".to_owned(), false, true, other)),
        "{after:?}"
    );
    assert!(!after.iter().any(|row| row.1));

    let source = format!("{THREE}{source}");
    let reply: serde_json::Value =
        serde_json::from_str(&caffeine_steps::tokens_json(&source)).unwrap();
    let keywords: Vec<String> = (reply["tokens"].as_array().unwrap().iter())
        .filter(|token| token["kind"] == "keyword")
        .map(|token| {
            let line = source.lines().nth(token["line"].as_u64().unwrap() as usize);
            let line: Vec<char> = line.unwrap().chars().collect();
            let from = token["start"].as_u64().unwrap() as usize;
            let to = from + token["length"].as_u64().unwrap() as usize;
            line[from..to].iter().collect()
        })
        .collect();
    for word in ["if", "else", "cases", "unrestrict"] {
        assert!(keywords.iter().any(|found| found == word), "{word}");
    }
}

/// `unpack` gives two rows that say the iff they were unpacked from, and
/// one that holds whatever the iff says is gray and says so. A line that
/// closes a supposition says what was supposed and what that gave. A
/// later arm whose test has an `or` keeps the test in brackets.
#[test]
fn unpacked_rows_and_closed_suppositions_say_where_they_came_from() {
    let hows = |source: &str| {
        let scope = read(source, source.rfind("close").unwrap()).scope.unwrap();
        let rows = scope.tree.as_ref().unwrap().detailed(source);
        let said = rows.into_iter().map(|(row, detail)| {
            let detail = detail.unwrap_or_default();
            let formula = match row {
                Row::Supposition(_, formula, _)
                | Row::Fact(_, formula, _)
                | Row::Goal(_, formula, _, _) => formula.to_owned(),
            };
            (formula, detail.gray, detail.from_iff, detail.how)
        });
        said.collect::<Vec<_>>()
    };
    let row =
        |formula: &str, gray: bool, how: &str| (formula.to_owned(), gray, false, how.to_owned());
    let unpack = "predicate P\npredicate Q\npostulate spec i { P iff (P or Q) }\n\
                  spec t { not P implies not Q }\nproof t {\n P iff (P or Q) by i\n \
                  unpack P iff (P or Q)\n \
                  not P implies not Q by not P implies not (P or Q)\n close\n}\n";
    let said = hows(unpack);
    let always = "unpacked from P iff P or Q · always true, whatever the iff says";
    assert_eq!(said[1], row("P implies (P or Q)", true, always));
    let other = row(
        "not P implies not (P or Q)",
        false,
        "unpacked from P iff P or Q",
    );
    assert_eq!(said[2], other);

    // Both rows are drawn though a later supposition opens one of them.
    let opened = "predicate P\npredicate Q\npostulate spec i { P iff Q }\nspec t { P implies Q }\n\
                  proof t {\n P iff Q by i\n unpack P iff Q\n assume P\n close\n}\n";
    let said = hows(opened);
    assert_eq!(said[1], row("P implies Q", false, "unpacked from P iff Q"));
    assert_eq!(
        said[2],
        row("not P implies not Q", false, "unpacked from P iff Q")
    );

    let nested = "predicate P\npredicate Q\nspec t { P implies (Q implies (P and Q)) }\n\
                  proof t {\n if P {\n  if Q {\n   P and Q by P\n  }\n  \
                  Q implies (P and Q) by Q implies (P and Q)\n }\n \
                  P implies (Q implies (P and Q)) by P implies (Q implies (P and Q))\n \
                  close\n}\n";
    let said = hows(nested);
    let inner = "follows from Q implies (P and Q) (from the block)";
    assert!(
        said.contains(&row("Q implies (P and Q)", false, inner)),
        "{said:?}"
    );
    // The outer arm is gray, and no iff gave it anything.
    assert!(said.contains(&row("P", true, "")));

    let arms = "predicate P\npredicate Q\npredicate R\npostulate spec i { P iff R }\n\
                spec t { R or not R }\nproof t {\n P iff R by i\n cases {\n  P or Q { }\n  \
                R or Q { }\n  else { }\n }\n R or not R by lem(R)\n close\n}\n";
    let said = hows(arms);
    let supposed: Vec<&str> = said.iter().map(|row| row.0.as_str()).collect();
    assert!(
        supposed.contains(&"R or Q") && supposed.contains(&"else"),
        "{supposed:?}"
    );
}

/// A finished block or hypothesis that a line or the goal uses is said as
/// the implication it shows, with where it was shown, and not as the
/// rows that showed it; and the row points out those rows.
#[test]
fn a_block_used_as_an_implication_is_said_as_one() {
    let said = |source: &str, formula: &str| {
        let scope = read(source, source.rfind("close").unwrap()).scope.unwrap();
        let rows = scope.tree.as_ref().unwrap().detailed(source);
        let mut rows = rows.into_iter().rev();
        let found = rows.find(|(row, _)| match row {
            Row::Fact(_, found, _) | Row::Goal(_, found, _, _) => *found == formula,
            Row::Supposition(..) => false,
        });
        let detail = found.unwrap().1.unwrap();
        let from: Vec<String> = detail
            .from
            .iter()
            .map(|span| text(source, *span).to_owned())
            .collect();
        (detail.how, from)
    };
    let head = "predicate P\npredicate Q\npredicate R\npredicate T\n\
                postulate spec pq { P implies Q }\npostulate spec qr { Q implies R }\n\
                postulate spec p { P }\npostulate spec nr { not R }\n\
                postulate spec lic { P implies T }\n";
    let block = format!(
        "{head}spec t {{ R }}\nproof t {{\n P by p\n if P {{\n  Q by pq\n  R by qr\n }}\n \
         R by P implies R\n close\n}}\n"
    );
    let (how, from) = said(&block, "R");
    assert_eq!(how, "follows from P implies R (from the block) · with P");
    assert_eq!(from, ["R by qr", "P {", "P by p"]);

    let flat = format!(
        "{head}spec t {{ not P }}\nproof t {{\n P implies T by lic\n not R by nr\n assume P\n Q by pq\n R by qr\n \
         not P by not R\n close\n}}\n"
    );
    let (how, from) = said(&flat, "not P");
    assert_eq!(how, "follows from not R · with P implies R (shown under P)");
    assert_eq!(from, ["not R by nr", "R by qr", "assume P"]);

    let goal = format!(
        "{head}spec t {{ P implies R }}\nproof t {{\n if P {{\n  Q by pq\n  R by qr\n }}\n \
         close\n}}\n"
    );
    let (how, from) = said(&goal, "P implies R");
    assert_eq!(how, "follows from P implies R (from the block)");
    assert_eq!(from, ["R by qr", "P {"]);
}

/// A line may cite a formula that is no row. The words then name the row
/// the checker says it used, and give the reason as it was written.
#[test]
fn a_cited_formula_that_is_no_row_is_not_said_to_be_one() {
    let source = "predicate Ada()\npredicate Bo()\n\
                  postulate spec adaSays { Ada() iff (not Ada() or not Bo()) }\n\
                  spec island { Ada() and not Bo() }\nproof island {\n  \
                  Ada() iff (not Ada() or not Bo()) by adaSays\n  \
                  if Ada() {\n    not Bo() by Ada()\n  } else {\n    false by Ada() and Bo()\n  }\n  \
                  Ada() and not Bo() by Ada()\n  close\n}\n";
    let scope = read(source, source.rfind("close").unwrap()).scope.unwrap();
    let rows = scope.tree.as_ref().unwrap().detailed(source);
    let how = |formula: &str| {
        let found = rows
            .iter()
            .find(|(row, _)| matches!(row, Row::Fact(_, found, _) if *found == formula));
        found.unwrap().1.as_ref().unwrap().how.clone()
    };
    assert_eq!(how("Ada and not Bo"), "follows from Ada() · with not Bo");
}

/// A proof is known by where it is. Two proofs of one spec are told
/// apart by which of them each is, and a postulated spec may have one.
#[test]
fn a_proof_is_named_by_its_place() {
    let two = "predicate P\npostulate spec p { P }\nspec t { P }\n\
               proof t {\n P by p\n close\n}\nproof t {\n P by p\n close\n}\n";
    let reply = read(two, two.rfind("close").unwrap());
    assert_eq!(reply.status(), Status::Checked);
    let scope = reply.scope.as_ref().unwrap();
    assert_eq!(
        reply.proof_around(scope.span).as_deref(),
        Some("t (2 of 2)")
    );
    let proved = reply.proved();
    let names: Vec<&str> = proved.iter().map(|(name, _, _)| name.as_str()).collect();
    assert_eq!(names, ["t (1 of 2)", "t (2 of 2)"]);
    let places: Vec<&str> = (proved.iter())
        .map(|(_, span, _)| &text(two, span.unwrap())[..7])
        .collect();
    assert_eq!(places, ["proof t", "proof t"]);
    assert!(proved[0].1.unwrap().start < proved[1].1.unwrap().start);
    assert_eq!(proved[1].2.heading_as(&proved[1].0), "t (2 of 2)");

    let postulated = "predicate P\npostulate spec p { P }\npostulate spec t { P }\n\
                      proof t {\n P by p\n close\n}\n";
    let reply = read(postulated, 0);
    assert_eq!(reply.status(), Status::Checked);
    assert_eq!(reply.proved()[0].0, "t");
    assert_eq!(
        reply.by_form(&reply.postulates),
        [(Form::Inline, vec!["p"])]
    );
}

/// A goal that `close` got from rows that do not say it is drawn as met,
/// and says the rows; one a row says already is that row.
#[test]
fn a_goal_met_without_a_line_says_what_it_follows_from() {
    let said = |source: &str| -> Vec<(String, bool, String)> {
        let scope = read(source, source.rfind("close").unwrap()).scope.unwrap();
        let rows = scope.tree.as_ref().unwrap().detailed(source).into_iter();
        let goals = rows.filter_map(|(row, detail)| match row {
            Row::Goal(_, formula, met, _) => Some((
                formula.to_owned(),
                met,
                detail.map(|detail| detail.how).unwrap_or_default(),
            )),
            _ => None,
        });
        goals.collect()
    };
    let cover = include_str!("../../../examples/steps/cover.open.caf");
    assert_eq!(
        said(cover),
        [(
            "F".to_owned(),
            true,
            "follows from A or B, A implies F, B implies F".to_owned()
        )]
    );
    let symmetry = include_str!("../../../examples/steps/symmetry.open.caf");
    assert_eq!(
        said(symmetry),
        [("y = x".to_owned(), true, "follows from x = y".to_owned())]
    );
    assert!(said(TWICE).is_empty());
}

/// A row lifted out of its braces names the rule it still rests on, and a
/// block that was not needed is a warning on the line that used it.
#[test]
fn a_lifted_row_names_its_rule_and_an_idle_block_is_remarked() {
    let names = "predicate A\npredicate R\npostulate spec r { R }\n\
                 postulate spec ar { A implies R }\npostulate spec nra { not R implies A }\n\
                 spec t { R }\nproof t {\n";
    let last = |proof: &str| -> (String, Vec<(bool, String)>) {
        let source = format!("{names}{proof}\n close\n}}\n");
        let reply = read(&source, source.rfind("close").unwrap());
        assert_eq!(reply.status(), Status::Checked, "{:?}", reply.error);
        let scope = reply.scope.unwrap();
        let rows = scope.tree.as_ref().unwrap().detailed(&source);
        let facts = rows
            .into_iter()
            .filter(|(row, _)| matches!(row, Row::Fact(0, ..)));
        let detail = facts.last().unwrap().1.unwrap();
        let remarks = detail.remarks.iter();
        let remarks = remarks.map(|remark| (remark.warning, remark.message.to_owned()));
        (detail.how.clone(), remarks.collect())
    };
    let lifted = last(" not R implies A by nra\n if A {\n  R by ar\n  unrestrict R\n }");
    assert!(
        lifted
            .0
            .starts_with("lifted out of its braces by unrestrict · got by the rule ar"),
        "{lifted:?}"
    );
    let idle = last(" R by r\n if A {\n } else {\n }\n R by lem(A)");
    let said = "Both cases use the earlier proof of R. Neither assumption is needed.";
    assert!(idle.1.contains(&(true, said.to_owned())), "{idle:?}");
}

/// A block that covers everything lifts what its branches share: the row
/// comes after the block, says so, and points at its line in each
/// branch. A block that leaves a case out lifts nothing and says which.
#[test]
fn a_block_lifts_what_its_branches_share() {
    let head = "predicate S\npredicate W\npredicate A\npostulate spec s { S implies A }\n\
                postulate spec w { (not S and W) implies A }\n\
                postulate spec b { (not S and not W) implies A }\nspec t { A }\nproof t {\n";
    let whole = format!(
        "{head} cases {{\n  S {{ A by s }}\n  W {{ A by w }}\n  else {{ A by b }}\n }}\n close\n}}\n"
    );
    let reply = read(&whole, whole.rfind("close").unwrap());
    assert_eq!(reply.status(), Status::Checked, "{:?}", reply.error);
    let scope = reply.scope.unwrap();
    let rows = scope.tree.as_ref().unwrap().detailed(&whole);
    let drawn: Vec<String> = (rows.iter())
        .map(|(row, _)| match row {
            Row::Supposition(depth, text, _) => format!("{depth} branch {text}"),
            Row::Fact(depth, text, _) => format!("{depth} fact {text}"),
            Row::Goal(depth, text, ..) => format!("{depth} goal {text}"),
        })
        .collect();
    assert_eq!(
        drawn,
        [
            "0 branch S",
            "1 fact A",
            "0 branch W",
            "1 fact A",
            "0 branch else",
            "1 fact A",
            "0 fact A",
        ]
    );
    let detail = |at: usize| rows[at].1.as_ref().unwrap();
    assert_eq!(detail(4).how, "the branch else: not S and not W");
    assert_eq!(
        detail(3).how,
        "got by the rule w · with W · uses the branch S above"
    );
    assert_eq!(detail(6).how, "shared by every branch");
    let from = detail(6).from.iter().map(|span| text(&whole, *span));
    let from: Vec<&str> = from.collect();
    for line in ["A by s", "A by w", "A by b"] {
        assert!(from.contains(&line), "{from:?}");
    }

    let short = format!("{head} cases {{\n  S {{ A by s }}\n  W {{ A by w }}\n }}\n close\n}}\n");
    let scope = read(&short, short.rfind("close").unwrap()).scope.unwrap();
    let rows = scope.tree.as_ref().unwrap().detailed(&short);
    let said: Vec<&str> = (rows.iter())
        .filter_map(|(_, detail)| detail.as_ref())
        .flat_map(|detail| detail.remarks.iter().map(|remark| remark.message))
        .collect();
    assert_eq!(said, ["Nothing is lifted. Missing: not S, not W"]);
}

/// What `terminates` asks is read apart from the goals, each with the
/// checker's own answer.
#[test]
fn what_terminates_asks_is_no_goal() {
    let source = "data N { Z, S(prev: N) }\npredicate P(N)\npostulate spec pz { P(Z) }\n\
                  postulate spec ps(n: N) { P(n) implies P(S(n)) }\nspec s(n: N) { P(n) }\n\
                  proof s {\n decreases n\n match n {\n Z { P(n) by pz }\n S(k) {\n \
                  terminates s(k)\n terminates s(n)\n P(k) by s(k)\n P(n) by ps(k)\n }\n }\n \
                  close\n}\n";
    let reply = read(source, source.rfind("close").unwrap());
    assert!(reply.status() == Status::Checked);
    let tree = reply.scope.unwrap().tree.unwrap();
    let asked: Vec<_> = (tree.terminates.iter())
        .map(|one| (one.call.as_str(), one.met))
        .collect();
    assert_eq!(asked, [("s(k)", true), ("s(n)", false)]);
    assert_eq!(tree.terminates[0].said(), "met");
    assert!(tree.terminates[1].said().contains("smaller"));
}

/// A `match` is drawn by the headings as they were typed, says which form
/// is missing on its last branch, and a file with data types is still
/// brought to the finder, which says why it adds nothing.
#[test]
fn a_match_reads_by_its_headings_and_names_the_missing_form() {
    let source = "sort Int\ndata Outcome { Worked(answer: Int), Cancelled }\n\
                  predicate Clean(Outcome)\npredicate Known(Outcome)\npredicate Late(Outcome)\n\
                  postulate spec worked(a: Int) { Clean(Worked(a)) }\n\
                  spec clean(o: Outcome) { (Known(o) and Late(o)) implies Clean(o) }\n\
                  proof clean {\n    assume Known(o) and Late(o)\n    match o {\n        \
                  Worked(a) { Clean(o) by worked(a) }\n    }\n    close\n}\n";
    let reply = read(source, source.rfind("close").unwrap());
    assert!(reply.ask_finder());
    let scope = reply.scope.unwrap();
    let rows = scope.tree.as_ref().unwrap().detailed(source);
    let said = |wanted: &str| {
        let row = rows.iter().find(|(row, _)| match row {
            Row::Supposition(_, formula, _)
            | Row::Fact(_, formula, _)
            | Row::Goal(_, formula, _, _) => *formula == wanted,
        });
        row.unwrap().1.as_ref().unwrap()
    };
    assert_eq!(said("Late(o)").how, "part of Known(o) and Late(o)");
    let branch = said("Worked(a)");
    assert_eq!(branch.how, "the branch Worked(a): o = Worked(a)");
    assert_eq!(
        branch.remarks[0].message,
        "Nothing is lifted. Missing: Cancelled"
    );
}

/// A proof that uses its own statement says so, and one whose lines all
/// hold names what it waits for.
#[test]
fn a_proof_says_when_it_uses_itself_and_what_it_waits_for() {
    let source = "data N { Z, S(prev: N) }\npredicate P(N)\npostulate spec pz { P(Z) }\n\
                  postulate spec ps(n: N) { P(n) implies P(S(n)) }\nspec s(n: N) { P(n) }\n\
                  proof s {\n decreases n\n match n {\n Z { P(n) by pz }\n S(k) {\n \
                  P(k) by s(k)\n P(n) by ps(k)\n }\n }\n close\n}\n";
    let scope = read(source, source.rfind("close").unwrap()).scope.unwrap();
    assert_eq!(scope.cut, 0);
    let rows = scope.tree.as_ref().unwrap().detailed(source);
    let how = |wanted: &str| {
        let row = (rows.iter())
            .find(|(row, _)| matches!(row, Row::Fact(_, formula, _) if *formula == wanted));
        row.unwrap().1.as_ref().unwrap().how.clone()
    };
    let own = "got by s(k): this proof uses its own statement, for something smaller";
    assert!(how("P(k)").starts_with(own), "{}", how("P(k)"));
    assert!(how("P(n)").starts_with("got by the rule "));

    let source = "data N { Z }\npredicate A\nspec a { A }\nspec b { A }\n\
                  proof a { A by b\nclose }\nproof b { close }\n";
    let reply = read(source, 0);
    assert_eq!(reply.proofs[0].waits, ["b"]);
    assert!(reply.proofs[1].waits.is_empty());
}

/// Rows the checker cut short are counted, and say so instead of how they
/// were got.
#[test]
fn rows_that_were_cut_say_so() {
    let row = |id: usize, more: &str| {
        format!(r##"{{"id":{id},"scope":0,"formula":"P…","span":{{"start":0,"end":1}}{more}}}"##)
    };
    let cut = r##","cut":true,"reason_kind":"cut","reason":"","inputs":[],"sources":[]"##;
    let json = format!(
        r##"{{"checker":"steps","checked":true,"status":"checked","error":null,"scope":{{"spec":"t",
        "span":{{"start":0,"end":1}},"cut":1,"tree":{{"root":0,"scopes":[{{"id":0}}],"facts":[{}]}}}}}}"##,
        row(0, cut)
    );
    let scope = Reply::parse(&json).unwrap().scope.unwrap();
    assert_eq!(scope.cut, 1);
    let rows = scope.tree.as_ref().unwrap().detailed("P");
    let how = &rows[0].1.as_ref().unwrap().how;
    assert_eq!(how, "cut short: the proof is too long to show in full");
}
