use super::*;
use std::collections::BTreeSet;

fn row(lits: &[Lit], marked: bool) -> Entry {
    Entry {
        clause: lits.to_vec(),
        sources: vec![100],
        marked,
    }
}

fn prove(db: &[Entry], target: &[Lit]) -> Outcome {
    force(db, &target.to_vec(), &mut Budget::default()).expect("test fit in budget")
}

#[test]
fn unlike_first_conflict_the_complete_closure_finds_the_cited_detour() {
    // A, D, A and D implies B, B implies A. Denying A alone immediately
    // conflicts with the first unit. Propagating further refutes D too.
    let db = [
        row(&[0], false),
        row(&[2], true),
        row(&[1, 3, 4], false),
        row(&[0, 5], false),
    ];
    let result = prove(&db, &[0]);
    assert!(result.clash && result.marked);
    assert_eq!(result.used, [0, 1, 2, 3]);
}

#[test]
fn a_closed_row_still_fires_each_direction_and_shares_the_inputs() {
    let db = [
        row(&[1], false),
        row(&[3], false),
        row(&[0, 2], false),
        row(&[1, 3], true),
    ];
    // The third row first forces 2, then 0 after reaching zero missing
    // members. Both causes are needed by the marked closing row.
    let result = prove(&db, &[]);
    assert!(result.clash && result.marked);
    assert_eq!(result.used, [0, 1, 2, 3]);
}

#[test]
fn selects_earliest_marked_root_and_keeps_an_ordinary_slice_when_idle() {
    let db = [
        row(&[0], false),
        row(&[1], false),
        row(&[4], true),
        row(&[0], true),
        row(&[0], true),
    ];
    let result = prove(&db, &[]);
    assert!(result.clash && result.marked);
    assert_eq!(result.used, [1, 3]);
    let fallback = prove(&db[..3], &[]);
    assert!(fallback.clash && !fallback.marked);
    assert_eq!(fallback.used, [0, 1]);
}

#[test]
fn explicit_tautological_pivots_close_but_never_force_new_signs() {
    let db = [
        row(&[0], false),
        row(&[1], false),
        row(&[3], true),
        row(&[0, 1, 2], false),
    ];
    let inert = prove(&db, &[]);
    assert!(inert.clash && !inert.marked);
    assert_eq!(inert.used, [0, 1]);

    let actual = [row(&[0], false), row(&[1], false), row(&[0, 1], true)];
    let used = prove(&actual, &[]);
    assert!(used.clash && used.marked);
    assert_eq!(used.used, [0, 1, 2]);
    let absent = prove(&[row(&[0], false), row(&[0, 1], true)], &[]);
    assert!(!absent.clash && !absent.marked && absent.used.is_empty());
}

#[test]
fn empty_row_can_close_without_forcing_a_phantom_value() {
    let result = prove(&[row(&[], false), row(&[2], true)], &[0]);
    assert!(result.clash && !result.marked);
    assert_eq!(result.used, [0]);
    let cited = prove(&[row(&[], true)], &[0]);
    assert!(cited.clash && cited.marked);
    assert_eq!(cited.used, [0]);
    assert!(!prove(&[], &[]).clash);
}

#[test]
fn long_chain_and_wide_literal_storage_are_bounded() {
    let mut db = vec![row(&[0], true)];
    db.extend((0..256).map(|atom| row(&[atom * 2 + 1, atom * 2 + 2], false)));
    let result = prove(&db, &[512]);
    assert!(result.clash && result.marked);
    assert_eq!(result.used.len(), 257);
    for lit in [1 << 30, usize::MAX] {
        assert!(force(&[], &vec![lit], &mut Budget::default()).is_none());
    }
}

// Independent full scans, deliberately without queue counts, XOR, causes
// or backward slicing. This model is only for enumerating tiny databases.
fn oracle(db: &[&Entry], target: &Clause) -> (bool, bool) {
    let mut proven: BTreeSet<_> = target.iter().map(|lit| lit ^ 1).collect();
    loop {
        let before = proven.len();
        for entry in db {
            let clause = &entry.clause;
            if clause.iter().any(|lit| clause.contains(&(lit ^ 1))) {
                continue;
            }
            for &head in clause {
                if clause
                    .iter()
                    .all(|&lit| lit == head || proven.contains(&(lit ^ 1)))
                {
                    proven.insert(head);
                }
            }
        }
        if proven.len() == before {
            break;
        }
    }
    let clashes = |entry: &&Entry| entry.clause.iter().all(|lit| proven.contains(&(lit ^ 1)));
    (
        db.iter().any(clashes),
        db.iter().any(|entry| entry.marked && clashes(entry)),
    )
}

#[test]
fn agrees_with_full_scans_and_each_slice_itself_still_clashes() {
    let clauses: Vec<Clause> = (0..16)
        .map(|bits| (0..4).filter(|lit| bits & (1 << lit) != 0).collect())
        .collect();
    for a in &clauses {
        for b in &clauses {
            for c in &clauses {
                let db = [row(a, false), row(b, true), row(c, false)];
                let view = [&db[0], &db[1], &db[2]];
                for target in &clauses {
                    let result = prove(&db, target);
                    assert_eq!((result.clash, result.marked), oracle(&view, target));
                    let slice: Vec<_> = result.used.iter().map(|&i| &db[i]).collect();
                    assert_eq!((result.clash, result.marked), oracle(&slice, target));
                }
            }
        }
    }
}
