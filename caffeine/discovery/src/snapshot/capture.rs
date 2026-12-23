use super::{
    Binder, Expr, Head, Id, Quant,
    datatypes::{self, sort_reference},
    declarations::{Role, Signature, logical_rank},
    division, mixed, real, term_symbol, word,
};
use serde_json::{Map, Value};

const DEPTH_LIMIT: usize = 128;
// Z3_OP_UNINTERPRETED at the fork pin and in the stock Z3 4.13.3 archive.
const FORK_UNINTERPRETED: u64 = 49167;
const STOCK_4_13_3_UNINTERPRETED: u64 = 45102;
const CONSTRUCTOR: u64 = 2048;
const RECOGNIZER: u64 = 2049;
const INDEXED_TESTER: u64 = 2050;
const ACCESSOR: u64 = 2051;

pub(super) fn snapshot_header<'a>(
    roots: &'a [Value],
    signature: &mut Signature,
) -> Result<&'a [Value], String> {
    let Some((header, assertions)) = roots.split_last().filter(|(last, _)| last.is_object()) else {
        return Ok(roots);
    };
    let (types, references) = datatypes::decode(header)?;
    signature.register_datatypes(types)?;
    for (sort, datatype) in references {
        signature.record_type_reference(sort, datatype)?;
    }
    signature.install_datatype_ranks()?;
    Ok(assertions)
}

pub(super) fn fact(raw: &Value, signature: &mut Signature) -> Result<Expr, String> {
    let (fact, sort) = descend(raw, signature, &mut Vec::new(), 0)?;
    if sort == "Bool" {
        Ok(fact)
    } else {
        Err(format!("snapshot fact has sort {sort}, expected Bool"))
    }
}

fn array(node: &Value) -> Result<&[Value], String> {
    node.as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| "expected a snapshot array".into())
}

fn text(node: &Value) -> Result<&str, String> {
    node.as_str()
        .ok_or_else(|| "expected a textual snapshot symbol".into())
}

fn sort_name(node: &Value, signature: &mut Signature) -> Result<String, String> {
    let (sort, datatype) = sort_reference(node)?;
    signature.record_type_reference(sort, datatype)
}

fn descend(
    raw: &Value,
    signature: &mut Signature,
    scope: &mut Vec<Binder>,
    depth: usize,
) -> Result<(Expr, String), String> {
    if depth >= DEPTH_LIMIT {
        return Err("snapshot term nesting limit exceeded".into());
    }
    let data = array(raw)?;
    match data {
        [tag, symbol, kind, sort, args] if tag == "app" && kind.as_u64().is_some() => {
            word::check_indexed_head(symbol)?;
            let symbol = text(symbol)?;
            let sort = sort_name(sort, signature)?;
            let raw_args = array(args)?;
            let (args, types) = raw_args
                .iter()
                .map(|arg| descend(arg, signature, scope, depth + 1))
                .collect::<Result<Vec<_>, _>>()?
                .into_iter()
                .unzip::<_, _, Vec<_>, Vec<_>>();
            let symbol = application(symbol, kind.as_u64().unwrap(), &types, &sort, signature)?;
            Ok((Expr::app(symbol, args), sort))
        }
        [tag, index, sort] if tag == "var" => variable(index, sort, signature, scope),
        [tag, binders, body, meta] if tag == "forall" || tag == "exists" => {
            let quant = quantifier(
                tag == "forall",
                binders,
                body,
                meta,
                signature,
                scope,
                depth,
            )?;
            Ok((Expr::Quant(Box::new(quant)), "Bool".into()))
        }
        _ => Err("unsupported or malformed raw snapshot node".into()),
    }
}

fn application(
    symbol: &str,
    kind: u64,
    inputs: &[String],
    sort: &str,
    signature: &mut Signature,
) -> Result<String, String> {
    let role = match kind {
        FORK_UNINTERPRETED | STOCK_4_13_3_UNINTERPRETED => Role::Plain,
        CONSTRUCTOR => Role::Constructor,
        ACCESSOR => Role::Accessor,
        RECOGNIZER | INDEXED_TESTER => Role::Tester(term_symbol(symbol)),
        _ => return interpreted(symbol, kind, inputs, sort),
    };
    mixed::check_declared_name(symbol)?;
    word::check_declared_name(symbol)?;
    real::check_declared_name(symbol, sort == "Real" || inputs.iter().any(|s| s == "Real"))?;
    let name = match &role {
        Role::Tester(constructor) => datatypes::tester(constructor),
        _ => term_symbol(symbol),
    };
    if role == Role::Plain {
        signature.record_application(&name, inputs, sort)?;
    } else {
        signature.check_datatype_application(&name, inputs, sort, &role)?;
    }
    Ok(name)
}

fn interpreted(symbol: &str, kind: u64, inputs: &[String], sort: &str) -> Result<String, String> {
    let symbol = super::interpreted_head(symbol, kind)?;
    let width = word::source_sort(sort);
    if let Some(literal) = word::captured_literal(symbol, kind, width, inputs.len())? {
        return Ok(literal.head());
    }
    if let Some(rank) = word::captured(symbol, kind)? {
        rank.check_result(
            inputs.iter().map(|ty| word::source_sort(ty)),
            width,
            sort == "Bool",
        )?;
        return Ok(rank.internal.into());
    }
    if let Some(rank) = mixed::captured(symbol, kind)? {
        rank.check(inputs, sort)?;
        return Ok(rank.internal.into());
    }
    real::require_kind(
        symbol,
        kind,
        sort == "Real" || inputs.iter().any(|s| s == "Real"),
    )?;
    if let Some(head) = real::special(symbol, kind, sort, inputs)? {
        return Ok(head);
    }
    let division = division::captured(symbol, kind)?;
    if logical_rank(symbol, inputs, sort)? {
        return Ok(division.unwrap_or(symbol).into());
    }
    Err(format!(
        "unsupported interpreted snapshot symbol '{symbol}' of kind {kind}"
    ))
}

fn variable(
    index: &Value,
    sort: &Value,
    signature: &mut Signature,
    scope: &[Binder],
) -> Result<(Expr, String), String> {
    let index = index
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or("invalid binder index")?;
    let sort = sort_name(sort, signature)?;
    let binding = scope
        .iter()
        .rev()
        .nth(index)
        .ok_or("unbound snapshot variable")?;
    if binding.sort != sort {
        return Err("snapshot variable sort does not match its binder".into());
    }
    if scope
        .iter()
        .rev()
        .take(index)
        .any(|b| b.name == binding.name)
    {
        return Err(format!(
            "captured snapshot binder '{}' has no unambiguous spelling",
            binding.name
        ));
    }
    Ok((Expr::Bound(index), sort))
}

fn binder(node: &Value, signature: &mut Signature) -> Result<Binder, String> {
    let [identifier, sort] = array(node)? else {
        return Err("expected a binder and sort".into());
    };
    let identifier = term_symbol(text(identifier)?);
    let sort = sort_name(sort, signature)?;
    Ok(Binder {
        name: identifier,
        sort,
    })
}

fn quantifier(
    universal: bool,
    binders: &Value,
    body: &Value,
    meta: &Value,
    signature: &mut Signature,
    scope: &mut Vec<Binder>,
    depth: usize,
) -> Result<Quant, String> {
    let binders = array(binders)?
        .iter()
        .map(|b| binder(b, signature))
        .collect::<Result<Vec<_>, _>>()?;
    if binders.is_empty()
        || binders
            .iter()
            .enumerate()
            .any(|(i, b)| binders[..i].iter().any(|a| a.name == b.name))
    {
        return Err("invalid quantifier binder group".into());
    }
    let outer = scope.len();
    scope.extend(binders.iter().cloned());
    let (body, sort) = descend(body, signature, scope, depth + 1)?;
    if sort != "Bool" {
        return Err("snapshot quantifier body must be Boolean".into());
    }
    let mut read = |term: &Value| descend(term, signature, scope, depth + 1).map(|(term, _)| term);
    let head = metadata(universal, binders, meta, &mut read)?;
    scope.truncate(outer);
    Ok(Quant { head, body })
}

fn id(node: &Value) -> Result<Option<Id>, String> {
    match node {
        Value::Null => Ok(None),
        Value::String(value) => Ok(Some(Id::Name(value.clone()))),
        Value::Object(value) if value.len() == 1 => value
            .get("int")
            .and_then(Value::as_u64)
            .map(|n| Some(Id::Number(n)))
            .ok_or_else(|| "invalid numeric snapshot identifier".into()),
        _ => Err("unsupported snapshot metadata identifier".into()),
    }
}

fn field<'a>(meta: &'a Map<String, Value>, name: &str) -> Result<&'a Value, String> {
    meta.get(name)
        .ok_or_else(|| format!("missing snapshot metadata '{name}'"))
}

fn metadata(
    universal: bool,
    binders: Vec<Binder>,
    meta: &Value,
    read: &mut impl FnMut(&Value) -> Result<Expr, String>,
) -> Result<Head, String> {
    let meta = meta
        .as_object()
        .filter(|map| map.len() == 5)
        .ok_or("invalid quantifier metadata")?;
    let patterns = array(field(meta, "patterns")?)?
        .iter()
        .map(|group| array(group)?.iter().map(&mut *read).collect())
        .collect::<Result<Vec<_>, _>>()?;
    let no_patterns = array(field(meta, "no_patterns")?)?
        .iter()
        .map(read)
        .collect::<Result<_, _>>()?;
    Ok(Head {
        universal,
        binders,
        qid: id(field(meta, "qid")?)?,
        skid: id(field(meta, "skid")?)?,
        weight: field(meta, "weight")?
            .as_u64()
            .ok_or("invalid quantifier weight")?,
        patterns,
        no_patterns,
    })
}
