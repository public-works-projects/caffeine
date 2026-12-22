use super::Snapshot;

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
    if let Some(index) = snapshot
        .facts
        .iter()
        .zip(read.facts)
        .position(|(a, b)| *a != b)
    {
        return Err(format!(
            "snapshot round trip changed assertion {}",
            index + 1
        ));
    }
    Ok(())
}
