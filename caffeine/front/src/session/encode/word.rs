//! FW-RANK. [SMTLIBBitVectors27] :funs and [SMTLIBQFBV27] extensions.
//! Word arguments have checked widths. Never introduce an opaque surrogate.
use super::Text;
use caffeine_kernel::syntax::word;

pub(super) fn application(head: &str, args: &[Text]) -> Result<Text, String> {
    if let Some((width, bits)) = word::literal(head)
        && args.is_empty()
    {
        return Ok(Text {
            smt: format!("(_ bv{bits} {width})"),
            caffeine: format!("word({width}, {bits})"),
        });
    }
    if let Some(source) = word::operator(head)
        && let Some(operator) = head.strip_prefix("$word.")
        && let [a, b] = args
    {
        return Ok(Text {
            smt: format!("(bv{operator} {} {})", a.smt, b.smt),
            caffeine: format!("{source}({}, {})", a.caffeine, b.caffeine),
        });
    }
    Err(format!("invalid checked word application '{head}'"))
}
