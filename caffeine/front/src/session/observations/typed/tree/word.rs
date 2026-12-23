//! R-ARITH-FW-01. [SMTLIBBitVectors27], FixedSizeBitVectors 2.7, :values
//! and :definition. Read native bit widths and unsigned payloads exactly.
use caffeine_kernel::syntax::word;
use serde_json::Value;

pub(super) const BNUM: u64 = 1024;
const INTERNAL: u64 = 49165;
const EXTRACT: u64 = 1059;
const SOURCE_WIDTH: u64 = 64;
const CAPTURE_WIDTH: u64 = 128;
const USER_PREFIX: &str = "$caffeine.user.";

pub(super) fn width(sort: &Value) -> Option<u64> {
    let fields = sort.as_object()?;
    let width = fields.get("word")?.as_u64()?;
    (fields.len() == 1 && (1..=CAPTURE_WIDTH).contains(&width)).then_some(width)
}

fn native_kind(name: &str) -> Option<u64> {
    Some(match name {
        "bvadd" => 1028,
        "bvsub" => 1029,
        "bvult" => 1045,
        "bvslt" => 1046,
        "bvule" => 1041,
        "bvsle" => 1042,
        // This fork reports overflow predicates at Z3_OP_INTERNAL.
        "bvuaddo" | "bvsaddo" | "bvusubo" | "bvssubo" => INTERNAL,
        _ => return None,
    })
}

pub(super) fn collides(name: &str) -> bool {
    native_kind(name).is_some() || word::reserved(name)
}

pub(super) fn alias(name: &str) -> Option<&str> {
    let source = name.strip_prefix(USER_PREFIX)?;
    native_kind(source).map(|_| source)
}

fn arg_width(node: &Value) -> Option<u64> {
    match node.as_array()?.as_slice() {
        [tag, _, kind, ty, args] if tag == "app" && kind.is_u64() && args.is_array() => width(ty),
        [tag, index, ty] if tag == "var" && index.is_u64() => width(ty),
        _ => None,
    }
}

pub(super) fn literal(name: &Value, sort: &Value, args: &[Value]) -> Option<String> {
    let text = name.as_str()?;
    let width = width(sort)?;
    if !args.is_empty()
        || text.is_empty()
        || text.len() > 39
        || (text.len() > 1 && text.starts_with('0'))
        || !text.bytes().all(|byte| byte.is_ascii_digit())
    {
        return None;
    }
    let value: u128 = text.parse().ok()?;
    if width < CAPTURE_WIDTH && value >= (1_u128 << width) {
        return None;
    }
    Some(if width <= SOURCE_WIDTH {
        format!("word({width}, {value})")
    } else {
        format!("(_ bv{value} {width})")
    })
}

pub(super) fn application(name: &str, kind: u64, ty: &Value, args: &[Value]) -> Option<String> {
    if native_kind(name)? != kind {
        return None;
    }
    let [left, right] = args else { return None };
    let size = arg_width(left)?;
    let result_matches = if matches!(name, "bvadd" | "bvsub") {
        width(ty) == Some(size)
    } else {
        ty == "Bool"
    };
    if arg_width(right) != Some(size) || !result_matches {
        return None;
    }
    if size > SOURCE_WIDTH {
        return Some(format!("{name}[{size}]"));
    }
    let rank = format!("$word.{}", name.strip_prefix("bv")?);
    Some(word::operator(&rank)?.into())
}

pub(super) fn indexed(head: &Value, kind: u64, ty: &Value, args: &[Value]) -> Option<String> {
    let fields = head.as_object()?;
    if fields.len() != 2 || fields.get("indexed")? != "extract" || kind != EXTRACT {
        return None;
    }
    let [operand] = args else { return None };
    let [high, low] = fields.get("indices")?.as_array()?.as_slice() else {
        return None;
    };
    let (high, low) = (high.as_u64()?, low.as_u64()?);
    let size = arg_width(operand)?;
    (low <= high && high < size && width(ty) == Some(high - low + 1))
        .then(|| format!("extract[{high}, {low}]"))
}
