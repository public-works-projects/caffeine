//! Exercise the real linked solver and independently recheck the proposed edits.
#![forbid(unsafe_code)]
use caffeine_front::{parser, session};

fn replay(source: &str, expected: &str) {
    let mut calls = 0;
    let reply = session::run_with_solver(source, true, |query| {
        calls += 1;
        let observation = caffeine_worker::solve(query)?;
        assert_eq!(observation.assertions.len(), 3);
        assert!(!observation.events.is_empty());
        Ok(observation)
    })
    .unwrap();
    assert!(calls > 0);
    assert_eq!(reply["checked"], false);
    let proposal = reply["proposal"]
        .as_str()
        .unwrap_or_else(|| panic!("{reply}"));
    assert_eq!(proposal, expected);
    let parsed = parser::parse(proposal).unwrap();
    caffeine_kernel::check(&parsed.decls, None).unwrap();
    println!("replayed {calls} solver queries");
}

fn main() {
    replay(
        include_str!("../../examples/twice.open.caf"),
        include_str!("../../examples/twice.caf"),
    );
    #[cfg(target_os = "emscripten")]
    replay(
        include_str!("../../examples/evalAgree.open.caf"),
        include_str!("../../examples/evalAgree.caf"),
    );
}
