use super::{Evidence, Names, Outcome, Pos, ProofScope, Replay, Term, append};
use crate::syntax::ProofLine;

pub(super) fn prefix<'a, 'p>(
    scope: &mut ProofScope,
    mut replay: Replay<'a, 'p>,
    target: &Term,
    lines: &'p [ProofLine],
    count: usize,
    close: Option<Pos>,
    reserved: &Names,
) -> Option<Replay<'a, 'p>> {
    for (i, line) in lines[..count].iter().enumerate() {
        let mut record = |event: Evidence<'_>| append(scope, reserved, i, event);
        match replay.advance(line, &mut record) {
            Ok(None) => continue,
            Ok(Some(mut open)) => {
                scope.error_pos = open.stopped_at();
                let blocked_use = open.decrease.is_some();
                scope.add_decrease(&mut open, None);
                if let Some((index, _, claim)) = open.checkpoint {
                    show_statement(scope, index, claim, reserved);
                } else if blocked_use && let Some((index, claim)) = replay.next_statement() {
                    show_statement(scope, index, claim, reserved);
                }
                scope.error = Some(open.message);
            }
            Err(e) => {
                scope.fail(e);
                if let Some((index, _)) = replay.pending() {
                    show_statement(scope, index, None, reserved);
                }
            }
        }
        return None;
    }
    if let Some((index, claim)) = replay.next_statement() {
        show_statement(scope, index, claim, reserved);
    }
    // An incomplete use can display its prerequisite. Discard all effects
    // of the probe and wait until the line ends before reporting its error.
    if replay.scope.group.is_some()
        && let Some(line @ ProofLine::Use(_)) = lines.get(count)
        && let Ok(Some(mut open)) = replay.clone().advance(line, &mut |_| {})
    {
        scope.add_decrease(&mut open, None);
    }
    if let Some(pos) = close {
        match replay.finish(target, true) {
            Outcome::Checked(_) => scope.goals.clear(),
            Outcome::Open(open) => scope.fail(pos.error(open.message)),
        }
        None
    } else {
        Some(replay)
    }
}

fn show_statement(scope: &mut ProofScope, index: usize, claim: Option<Term>, reserved: &Names) {
    scope.check = Some(index);
    let text = claim.map_or_else(
        || "Pending statement (target unavailable at this point)".into(),
        |claim| claim.display_in(reserved).to_string(),
    );
    scope.goals.insert(0, text);
}
