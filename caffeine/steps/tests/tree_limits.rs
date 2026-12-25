#![forbid(unsafe_code)]
use caffeine_steps::check_source;
use serde_json::Value;

#[test]
fn a_late_chain_uses_each_opening_once_without_enumerating_subsequences() {
    let goal = (0..20).fold("R()".to_owned(), |g, _| format!("P() implies ({g})"));
    let source = format!(
        "predicate P() predicate R()
postulate spec chain {{ {goal} }}
spec test {{ {goal} }}
proof test {{
{} {goal} by chain()
close }}",
        " assume P()\n".repeat(20)
    );
    let doc: Value =
        serde_json::from_str(&check_source(&source, source.find("close").unwrap())).unwrap();
    assert_eq!(doc["checked"], true, "{}", doc["error"]);
    assert_eq!(doc["scope"]["tree"]["facts"].as_array().unwrap().len(), 41);
}

#[test]
fn fold_direct_opening_only_at_the_opening_prefix() {
    let source = "predicate P() predicate Q()
    postulate spec pq { P() implies Q() }
    spec trial { P() implies Q() }
    proof trial {
        P() implies Q() by pq()
        assume P()
        close
    }";
    let inspect = |word: &str| {
        serde_json::from_str::<Value>(&check_source(source, source.find(word).unwrap())).unwrap()
    };
    let before = inspect("assume");
    let after = inspect("close");
    assert_eq!(after["checked"], true);
    assert!(before["scope"]["tree"]["facts"][0]["folded_into"].is_null());
    let facts = &after["scope"]["tree"]["facts"];
    assert_eq!(facts[0]["folded_into"], serde_json::json!([2]));
    assert_eq!(facts[2]["implication"], 0);
    assert_eq!(facts[2]["assumption"], 1);
    assert_eq!(facts[0]["reason"], "pq");
}

// Ordinary files. The number of lines, premises or proofs must not use up the
// work, and the size of the reply decides nothing.
#[test]
fn ordinary_long_files_check() {
    let files = [
        include_str!("limits/long-chain.caf"),
        include_str!("limits/three-proofs.caf"),
        include_str!("limits/many-premises.caf"),
        include_str!("limits/ring.caf"),
    ];
    for source in files {
        let reply: serde_json::Value =
            serde_json::from_str(&caffeine_steps::check_source(source, source.len())).unwrap();
        assert_eq!(reply["checked"], true, "{}", reply["error"]);
    }
}

// Every branch opens a long formula, so the whole reply is too long. The
// proof still counts, and each row that is cut keeps its place and says so.
#[test]
fn a_long_reply_is_cut_and_says_so() {
    let names: Vec<_> = (0..150)
        .map(|i| format!("Q{i}{}", "q".repeat(120)))
        .collect();
    let declared: String = names
        .iter()
        .map(|name| format!("predicate {name}\n"))
        .collect();
    let long = names.join(" or ");
    let reply = |blocks: usize| -> Value {
        let source = format!(
            "predicate A predicate B\n{declared}postulate spec ab {{ A or B }}
postulate spec al {{ A implies ({long}) }}
spec t {{ A or B }}
proof t {{
A or B by ab
A implies ({long}) by al
{}close }}",
            "cases { A { } B { } }\n".repeat(blocks)
        );
        let at = source.rfind("close").unwrap();
        serde_json::from_str(&check_source(&source, at)).unwrap()
    };
    let (short, long) = (reply(2), reply(300));
    assert_eq!(short["checked"], true, "{}", short["error"]);
    assert!(short["scope"].get("cut").is_none());
    assert_eq!(long["checked"], true, "{}", long["error"]);
    let rows = long["scope"]["tree"]["facts"].as_array().unwrap();
    // Two rows before the blocks. Each block has two headings and one opening.
    assert_eq!(rows.len(), 902);
    let cut = rows.iter().filter(|row| row["cut"] == true).count();
    assert!(cut > 0 && cut < rows.len());
    assert_eq!(long["scope"]["cut"], cut);
    for (id, row) in rows.iter().enumerate() {
        assert_eq!(row["id"], id);
        assert_ne!(row["formula"], "");
        assert!(row["span"]["end"].is_u64() && row["scope"].is_u64());
    }
}
