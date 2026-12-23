use super::{Expr, Snapshot, real};

pub(super) fn snapshot(snapshot: &Snapshot, rendered: &str) -> Result<(), String> {
    let read = super::parse::read(rendered)?;
    if snapshot.signature != read.signature {
        return Err("snapshot declarations changed".into());
    }
    if snapshot.facts.len() != read.facts.len() {
        return Err(format!(
            "snapshot round trip expected {} assertions, found {}",
            snapshot.facts.len(),
            read.facts.len()
        ));
    }
    if snapshot.facts.iter().any(real::expands)
        != (rendered.lines().next() == Some(real::REPEATING_NOTE))
    {
        return Err("repeating Real snapshot numeral disclosure changed".into());
    }
    if let Some(index) = snapshot
        .facts
        .iter()
        .zip(read.facts)
        .position(|(a, b)| !reentry_matches(a, &b))
    {
        return Err(format!(
            "snapshot round trip changed assertion {}",
            index + 1
        ));
    }
    Ok(())
}

fn reentry_matches(raw: &Expr, copied: &Expr) -> bool {
    if !real::expands(raw) {
        return raw == copied;
    }
    let mut lowered = raw.clone();
    real::expand_reentry(&mut lowered);
    &lowered == copied
}
