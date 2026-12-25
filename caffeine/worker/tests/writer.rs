#![forbid(unsafe_code)]

// Run with bash build-discovery.sh --test so parent and worker use the
// same source-derived build ID. Each query has a fresh worker and socket.
use caffeine_harness::Observation;
use caffeine_harness::evidence::{Frame, Message, build_id};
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
#[test]
#[ignore = "requires native discovery build ID"]
fn steps_writer_uses_fresh_processes_and_keeps_observed_argument_order() {
    let run = |source: &str| -> Value {
        let raw = caffeine_harness::suggest_steps_source(source, |script| {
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
        let raw = caffeine_harness::suggest_steps_source(source, |script| {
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
    let raw = caffeine_harness::suggest_steps_source(source, |script| {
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
    let raw = caffeine_harness::suggest_steps_source(&open, |script| {
        Ok(observe(script.strip_prefix("; caffeine-close\n").unwrap()))
    });
    let r: Value = serde_json::from_str(&raw).unwrap();
    assert_eq!(r["proposal"], proof, "{r}");
    assert_eq!(r["cases"][0]["lines"], json!([line]));
    assert_eq!(r["lines"][0]["observed"]["rule"], "excl");
    assert_eq!(r["lines"][0]["observed"]["arguments"], json!(["a"]));
    assert_eq!(r["lines"][0]["constructed"]["premises"], json!([]));
}

#[path = "writer/survey.rs"]
mod survey;

#[test]
#[ignore = "requires native discovery build ID"]
fn steps_from_scratch_survey() {
    survey::survey(|source| {
        caffeine_harness::suggest_steps_source(source, |script| {
            Ok(observe(script.strip_prefix("; caffeine-close\n").unwrap()))
        })
    });
}
