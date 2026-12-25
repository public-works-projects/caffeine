#![forbid(unsafe_code)]

// Run with bash build-discovery.sh --test so parent and worker use the
// same source-derived build ID. Each query has a fresh worker and socket.
use caffeine_discovery::{Observation, snapshot::replay_parametric};
use caffeine_evidence::{Frame, Message, build_id};
use caffeine_front::service::describe_observation;
use serde_json::{Value, json};
use std::os::{fd::OwnedFd, unix::net::UnixStream};
use std::process::{Command, Stdio};
use std::time::Duration;

fn observe(script: &str) -> Observation {
    let id = build_id().unwrap();
    let (mut socket, peer) = UnixStream::pair().unwrap();
    socket
        .set_read_timeout(Some(Duration::from_secs(15)))
        .unwrap();
    let mut worker = Command::new(env!("CARGO_BIN_EXE_caffeine-worker"))
        .stdin(Stdio::from(OwnedFd::from(peer)))
        .spawn()
        .unwrap();
    let query = Message::Query(format!("; caffeine-close\n{script}"));
    Frame::new(1, 0, query).unwrap().send(&mut socket).unwrap();
    let mut obs = Observation::default();
    for seq in 1..=1024 {
        let frame = Frame::read(&mut socket, id, Some(1), seq).unwrap();
        match frame.payload {
            Message::Assertions(rows) if seq == 1 => obs.assertions = rows,
            Message::Events(events) => obs.events.extend(events),
            Message::Result(output) => {
                obs.output = output;
                break;
            }
            other => panic!("unexpected worker reply {other:?} for {script}"),
        }
    }
    assert!(worker.wait().unwrap().success());
    assert_eq!(obs.assertions.len(), 3);
    obs
}

// SMT re-entry changes numeric quantifier IDs to their textual #N spelling.
// No other metadata, binding, rank or formula is allowed to change.
fn textual_ids(value: &mut Value) {
    match value {
        Value::Array(items) => items.iter_mut().for_each(textual_ids),
        Value::Object(fields) => {
            for (key, v) in fields {
                if matches!(key.as_str(), "qid" | "skid")
                    && let Some(n) = v.get("int").and_then(Value::as_u64)
                {
                    *v = json!(format!("#{n}"));
                } else {
                    textual_ids(v);
                }
            }
        }
        _ => {}
    }
}

fn round_trip(src: &str, verdict: &str) -> Value {
    let obs = observe(src);
    assert_eq!(obs.output.lines().next(), Some(verdict));
    let result = describe_observation(&obs).unwrap();
    assert!(result.get("checked").is_none());
    for (i, raw) in obs.assertions.iter().enumerate() {
        let page = &result["snapshots"][i];
        assert_eq!(page["copyable"], false, "{page}");
        assert!(page.get("error").is_none(), "{page}");
        let script = replay_parametric(raw).unwrap();
        let reopened = observe(&script);
        assert_eq!(reopened.output.lines().next(), Some(verdict), "{script}");
        let mut expected: Value = serde_json::from_str(raw).unwrap();
        textual_ids(&mut expected);
        let actual: Value = serde_json::from_str(&reopened.assertions[0]).unwrap();
        assert_eq!(actual, expected, "{script}");
    }
    for event in result["typed_events"].as_array().unwrap() {
        let i = event["index"].as_u64().unwrap() as usize;
        assert_eq!(result["event_kinds"][i], event["kind"]);
        assert!(
            !result["observations"][i]
                .as_str()
                .unwrap()
                .contains("unavailable")
        );
    }
    result
}

fn events<'a>(report: &'a Value, kind: &str) -> Vec<&'a Value> {
    report["typed_events"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|e| e["kind"] == kind)
        .map(|e| &e["data"])
        .collect()
}

#[test]
#[ignore = "requires a matched discovery build"]
fn instantiation_ranks_do_not_collapse() {
    let report = round_trip(include_str!("../../examples/specialization.smt2"), "unsat");
    let specs = events(&report, "specialize");
    let calls = events(&report, "requested");
    assert_eq!(calls.len(), 2);
    assert_eq!(calls[0]["arguments"], calls[1]["arguments"]);
    for sort in ["U", "V"] {
        assert!(
            specs
                .iter()
                .any(|s| s["substitution"] == json!([[{"var":"A"},sort]]))
        );
        assert!(calls.iter().any(|e| e["quantifier"][0][2][4][1][3] == sort));
    }
    let qi = round_trip(include_str!("sorts/qi.smt2"), "unsat");
    let requests = events(&qi, "requested");
    assert_eq!(requests.len(), 2);
    assert_ne!(
        requests[0]["arguments"][0][3],
        requests[1]["arguments"][0][3]
    );
}

#[test]
#[ignore = "requires a matched discovery build"]
fn ground_specialization_is_visible_after_preprocessing() {
    for (kind, src) in [
        ("der", include_str!("sorts/der.smt2")),
        ("skolem", include_str!("sorts/skolem.smt2")),
        ("skolem", include_str!("sorts/skolem-fun.smt2")),
    ] {
        let report = round_trip(src, "unsat");
        let early = events(&report, kind);
        assert_eq!(early.len(), 1);
        assert_eq!(early[0]["term"][0][3], json!({"var":"A"}));
        assert!(!events(&report, "specialize").is_empty());
        if kind == "der" {
            assert_eq!(events(&report, "specialize").len(), 2);
            assert!(events(&report, "requested").is_empty());
        }
    }
}

#[test]
#[ignore = "requires a matched discovery build"]
fn distinct_sort_arguments_survive_copying() {
    let report = round_trip(include_str!("sorts/snapshot-divergence.smt2"), "sat");
    for page in report["snapshots"].as_array().unwrap() {
        let text = page["ordered"].as_str().unwrap();
        assert!(text.contains("Box[U]") && text.contains("Box[V]"), "{text}");
    }
    for src in [
        include_str!("sorts/length-int.smt2"),
        include_str!("sorts/length-bool.smt2"),
        include_str!("sorts/list.smt2"),
        include_str!("sorts/identity.smt2"),
    ] {
        round_trip(src, "unsat");
    }
}

#[test]
#[ignore = "requires a matched discovery build"]
fn specialization_example_is_live_and_inspection_only() {
    let reply: Value =
        serde_json::from_str(&caffeine_worker::specialization_example().unwrap()).unwrap();
    assert_eq!(reply["status"], "inspection");
    assert_eq!(reply["checked"], false);
    assert!(reply["proposal"].is_null());
    let case = &reply["cases"][0];
    assert_eq!(case["checked"], false);
    assert_eq!(case["solver"], "Z3 reports unsatisfiable assertions");
    assert!(case.get("query").is_none());
    assert_eq!(
        case["smt"],
        include_str!("../../examples/specialization.smt2")
    );
    assert_eq!(case["solver_result"]["answer"], "unsat");
    assert!(case["solver_result"]["reason_unknown"].is_null());
    assert_eq!(case["snapshots"].as_array().unwrap().len(), 3);
    for stage in case["snapshots"].as_array().unwrap() {
        assert_eq!(stage["copyable"], false);
        assert!(stage.get("error").is_none());
    }
    for sort in ["U", "V"] {
        let label = format!("Sort specialization · 'A ↦ {sort}");
        assert!(
            case["observations"]
                .as_array()
                .unwrap()
                .iter()
                .any(|message| { message.as_str().is_some_and(|s| s.starts_with(&label)) })
        );
    }
}

#[test]
#[ignore = "requires a matched discovery build"]
fn nested_carriers_reopen_and_seedless_families_never_reach_the_worker() {
    use caffeine_front::service::suggest_source;
    let no_search = |_| panic!("unexpected solver invocation");
    let invalid = "data Box[A] = Pack(A)
data Tree = Node(Box[Tree])
spec empty(t: Tree) { true }
proof empty { close }";
    let reply: Value = serde_json::from_str(&suggest_source(invalid, no_search)).unwrap();
    assert_eq!(reply["status"], "input-error", "{reply}");
    assert!(reply["cases"].as_array().unwrap().is_empty());

    let source = "data List[A] = Nil | Cons(A, List[A])
data Tree = Node(List[Tree])
spec finite(t: Tree) { not (t = Node(Cons[Tree](t, Nil[Tree]))) }
proof finite { close }";
    let reply: Value = serde_json::from_str(&suggest_source(source, no_search)).unwrap();
    assert_eq!(reply["checked"], true, "{reply}");
    let script = reply["cases"][0]["smt"].as_str().unwrap();
    let leaf = script.replace("(Cons t (as Nil (List Tree)))", "(as Nil (List Tree))");
    assert_ne!(script, leaf, "{script}");
    round_trip(script, "unsat");
    round_trip(&leaf, "sat");
}

#[test]
#[ignore = "requires native discovery build ID"]
fn steps_writer_uses_fresh_processes_and_keeps_observed_argument_order() {
    let run = |source: &str| -> Value {
        let raw = caffeine_front::service::suggest_steps_source(source, |script| {
            Ok(observe(script.strip_prefix("; caffeine-close\n").unwrap()))
        });
        serde_json::from_str(&raw).unwrap()
    };
    let control = run(include_str!(
        "../../examples/steps/twice-unoffered.open.caf"
    ));
    assert!(control["proposal"].is_null(), "{control}");
    assert_eq!(control["cases"][0]["not_offered"], json!(["step"]));
    assert!(
        !control["cases"][0]["smt"]
            .as_str()
            .unwrap()
            .contains(":qid")
    );
    assert!(
        control["error"]
            .as_str()
            .unwrap()
            .contains("Not offered: step")
    );
    let open = include_str!("../../examples/steps/twice.open.caf");
    let reply = run(open);
    assert_eq!(
        reply["cases"][0]["lines"],
        json!([
            "P(a) implies P(f(a)) by step(a)",
            "P(f(a)) implies P(f(f(a))) by step(f(a))",
            "P(f(f(a))) by P(f(a))"
        ]),
        "{reply}"
    );
    let partial = open.replace("    close", "    P(f(a)) by step(a)\n    close");
    let reply = run(&partial);
    assert_eq!(
        reply["cases"][0]["lines"],
        json!([
            "P(f(a)) implies P(f(f(a))) by step(f(a))",
            "P(f(f(a))) by P(f(a))"
        ]),
        "{reply}"
    );

    let multi = "sort A sort B predicate P(A,B) predicate Q(B,A)
        postulate spec swap(x:A,y:B) { P(x,y) implies Q(y,x) }
        spec trial(a:A,b:B) { P(a,b) implies Q(b,a) } proof trial { allow swap\nclose }";
    let reply = run(multi);
    assert_eq!(
        reply["lines"][0]["observed"]["arguments"],
        json!(["a", "b"]),
        "{reply}"
    );
    let both = include_str!("../../examples/steps/both.caf");
    let empty = format!(
        "{}proof trial {{ allow both, supply\n}}",
        both.split_once("proof trial").unwrap().0
    );
    let reply = run(&empty);
    assert_eq!(
        reply["cases"][0]["lines"],
        json!([
            "Q(a) by supply(a)",
            "P(a) implies (Q(a) implies R(a)) by both(a)",
            "assume P(a)",
            "R(a) by P(a) and Q(a)",
            "close"
        ]),
        "{reply}"
    );
}

#[test]
#[ignore = "requires native discovery build ID"]
fn steps_equality_keeps_congruence_out_of_replay() {
    for (source, count) in [
        (include_str!("../../examples/steps/oneToOne.open.caf"), 3),
        (include_str!("../../examples/steps/transport.open.caf"), 5),
    ] {
        let raw = caffeine_front::service::suggest_steps_source(source, |script| {
            Ok(observe(script.strip_prefix("; caffeine-close\n").unwrap()))
        });
        let reply: Value = serde_json::from_str(&raw).unwrap();
        assert_eq!(reply["checked"], false);
        assert!(reply["proposal"].is_string(), "{reply}");
        assert_eq!(reply["lines"].as_array().unwrap().len(), count, "{reply}");
    }
}

#[test]
#[ignore = "requires native discovery build ID"]
fn steps_splits_conjunctive_outputs_without_new_reasons() {
    let source = include_str!("../../examples/steps/parts.open.caf");
    let raw = caffeine_front::service::suggest_steps_source(source, |script| {
        Ok(observe(script.strip_prefix("; caffeine-close\n").unwrap()))
    });
    let r: Value = serde_json::from_str(&raw).unwrap();
    assert_eq!(
        r["cases"][0]["lines"],
        json!([
            "P(a) implies (Q(a) and R(a)) by pair(a)",
            "(P(a) and Q(a)) implies S(a) by finish(a)",
            "S(a) by P(a) and Q(a)"
        ]),
        "{r}"
    );
}

#[test]
#[ignore = "requires native discovery build ID"]
fn steps_exclusion_uses_one_fork_instance_and_no_synthetic_assumptions() {
    let source = include_str!("../../examples/steps/clauses.caf");
    let proof = source.split_once("spec backwards").unwrap().0;
    let line = "not (P(a) and Q(a)) by excl(a)";
    let open = proof.replace(&format!("    {line}\n"), "");
    let raw = caffeine_front::service::suggest_steps_source(&open, |script| {
        Ok(observe(script.strip_prefix("; caffeine-close\n").unwrap()))
    });
    let r: Value = serde_json::from_str(&raw).unwrap();
    assert_eq!(r["proposal"], proof, "{r}");
    assert_eq!(r["cases"][0]["lines"], json!([line]));
    assert_eq!(r["lines"][0]["observed"]["rule"], "excl");
    assert_eq!(r["lines"][0]["observed"]["arguments"], json!(["a"]));
    assert_eq!(r["lines"][0]["constructed"]["premises"], json!([]));
}

#[path = "sorts/survey.rs"]
mod survey;

#[test]
#[ignore = "requires native discovery build ID"]
fn steps_from_scratch_survey() {
    survey::survey(|source| {
        caffeine_front::service::suggest_steps_source(source, |script| {
            Ok(observe(script.strip_prefix("; caffeine-close\n").unwrap()))
        })
    });
}
