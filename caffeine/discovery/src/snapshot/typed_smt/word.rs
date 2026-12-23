//! [SMTLIBBitVectors27], :funs. Native-only forms observed after preprocessing
//! may be replayed from their typed capture. They have no editable Caffeine
//! syntax. The fork pins the operator kinds and records both extract indices.
use super::{array, sorts::Sort};
use crate::snapshot::word::{self, Width};
use serde_json::Value;

const CONCAT: u64 = 1056;
const EXTRACT: u64 = 1059;
const PLAIN: [(u64, &str); 7] = [
    (1027, "bvneg"),
    (1030, "bvmul"),
    (1043, "bvuge"),
    (1044, "bvsge"),
    (1047, "bvugt"),
    (1048, "bvsgt"),
    (CONCAT, "concat"),
];

pub(super) fn conflicts(head: &str, inputs: &[Sort<'_>], output: &Sort<'_>) -> bool {
    PLAIN
        .iter()
        .any(|(kind, name)| *name == head && rank(*kind, inputs, output))
}

pub(super) fn indexed(
    descriptor: &Value,
    kind: u64,
    inputs: &[Sort<'_>],
    output: &Sort<'_>,
) -> Result<String, String> {
    if kind != EXTRACT
        || descriptor
            .as_object()
            .is_none_or(|object| object.len() != 2)
        || descriptor.get("indexed").and_then(Value::as_str) != Some("extract")
    {
        return Err("unsupported or malformed indexed Word snapshot operator".into());
    }
    let indices = descriptor
        .get("indices")
        .ok_or("missing Word extract indices")?;
    let ([hi, lo], [input], Some(result)) = (array(indices)?, inputs, output.word()) else {
        return Err("invalid snapshot Word extract rank".into());
    };
    let hi = hi.as_u64().ok_or("invalid Word extract upper index")?;
    let lo = lo.as_u64().ok_or("invalid Word extract lower index")?;
    if input.word().is_none_or(|width| hi >= width.bits())
        || lo > hi
        || hi - lo + 1 != result.bits()
    {
        return Err("Word extract indices disagree with the snapshot rank".into());
    }
    Ok(format!("(_ extract {hi} {lo})"))
}

pub(super) fn interpreted(
    head: &str,
    kind: u64,
    inputs: &[Sort<'_>],
    output: &Sort<'_>,
) -> Result<Option<String>, String> {
    if let Some(literal) = word::captured_literal(head, kind, output.word(), inputs.len())? {
        return Ok(Some(literal.smt()));
    }
    if let Some(rank) = word::captured(head, kind)? {
        rank.check_result(
            inputs.iter().map(Sort::word),
            output.word(),
            output == &Sort::Builtin("Bool"),
        )?;
        return Ok(Some(rank.native.into()));
    }
    plain(head, kind, inputs, output).map(|matched| matched.then(|| head.into()))
}

fn plain(head: &str, kind: u64, inputs: &[Sort<'_>], output: &Sort<'_>) -> Result<bool, String> {
    let Some((_, expected)) = PLAIN.iter().find(|(id, _)| *id == kind) else {
        return Ok(false);
    };
    if head != *expected || !rank(kind, inputs, output) {
        return Err(format!(
            "invalid native Word snapshot rank or kind for '{head}'"
        ));
    }
    Ok(true)
}

fn rank(kind: u64, inputs: &[Sort<'_>], output: &Sort<'_>) -> bool {
    let width = output.word();
    let bits = |sort: &Sort<'_>| sort.word().map(Width::bits);
    match (kind, inputs) {
        (1027, [a]) => width.is_some() && a.word() == width,
        (1030, [a, b]) => width.is_some() && a.word() == width && b.word() == width,
        (CONCAT, [a, b]) => {
            matches!((bits(a), bits(b), bits(output)), (Some(a), Some(b), Some(w)) if a + b == w)
        }
        (1043 | 1044 | 1047 | 1048, [a, b]) => {
            *output == Sort::Builtin("Bool") && a.word().is_some() && a.word() == b.word()
        }
        _ => false,
    }
}
