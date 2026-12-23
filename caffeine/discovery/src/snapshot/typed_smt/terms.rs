use super::{
    DEPTH, array,
    catalog::Catalog,
    datatypes::{ACCESSOR, CONSTRUCTOR, INDEXED_TESTER, RECOGNIZER},
    name,
    sorts::Sort,
    symbol,
};
use crate::snapshot::{
    declarations::{integer, logical_rank},
    division, mixed, real, word,
};
use serde_json::{Map, Value};
use std::collections::BTreeSet;
use std::fmt::Write;

const FORK_UNINTERPRETED: u64 = 49167;
const STOCK_4_13_3_UNINTERPRETED: u64 = 45102;

type Binder<'a> = (&'a str, Sort<'a>);
type Term<'a> = (String, Sort<'a>);

pub(super) fn fact<'a>(raw: &'a Value, catalog: &mut Catalog<'a>) -> Result<String, String> {
    boolean(descend(raw, catalog, &mut Vec::new(), 0)?)
}

fn descend<'a>(
    raw: &'a Value,
    catalog: &mut Catalog<'a>,
    scope: &mut Vec<Binder<'a>>,
    depth: usize,
) -> Result<Term<'a>, String> {
    if depth == DEPTH {
        return Err("typed snapshot term nesting limit exceeded".into());
    }
    match array(raw)? {
        [tag, head, kind, sort, args] if tag == "app" => {
            let kind = kind.as_u64().ok_or("invalid snapshot application kind")?;
            let output = Sort::read(sort, 0)?;
            catalog.sorts.record(&output, None)?;
            let raw_args = array(args)?;
            let (terms, inputs) = raw_args
                .iter()
                .map(|arg| descend(arg, catalog, scope, depth + 1))
                .collect::<Result<Vec<_>, _>>()?
                .into_iter()
                .unzip::<_, _, Vec<_>, Vec<_>>();
            let head = if head.is_object() {
                unshadowed("extract", scope)?;
                super::word::indexed(head, kind, &inputs, &output)?
            } else {
                let head = name(head)?;
                unshadowed(head, scope)?;
                application(head, kind, &inputs, &output, catalog, scope)?
            };
            let text = if terms.is_empty() {
                head
            } else {
                format!("({head} {})", terms.join(" "))
            };
            Ok((text, output))
        }
        [tag, index, sort] if tag == "var" => variable(index, sort, scope),
        [tag, binders, body, metadata] if tag == "forall" || tag == "exists" => {
            let keyword = if tag == "forall" { "forall" } else { "exists" };
            let expr = quantifier(keyword, binders, body, metadata, catalog, scope, depth + 1)?;
            Ok((expr, Sort::Builtin("Bool")))
        }
        _ => Err("unsupported or malformed typed snapshot term".into()),
    }
}

fn application<'a>(
    head: &'a str,
    kind: u64,
    inputs: &[Sort<'a>],
    output: &Sort<'a>,
    catalog: &mut Catalog<'a>,
    scope: &[Binder<'a>],
) -> Result<String, String> {
    let uses_real = output == &Sort::Builtin("Real") || inputs.contains(&Sort::Builtin("Real"));
    let declared = matches!(
        kind,
        FORK_UNINTERPRETED
            | STOCK_4_13_3_UNINTERPRETED
            | CONSTRUCTOR
            | ACCESSOR
            | RECOGNIZER
            | INDEXED_TESTER
    );
    if declared && super::word::conflicts(head, inputs, output) {
        return Err(format!(
            "snapshot declaration '{head}' collides with a native Word operator"
        ));
    }
    match kind {
        FORK_UNINTERPRETED | STOCK_4_13_3_UNINTERPRETED => {
            real::check_declared_name(head, uses_real)?;
            catalog.function(head, inputs, output)
        }
        CONSTRUCTOR | ACCESSOR | RECOGNIZER | INDEXED_TESTER => {
            mixed::check_declared_name(head)?;
            word::check_declared_name(head)?;
            real::check_declared_name(head, uses_real)?;
            catalog.datatypes.application(kind, head, inputs, output)
        }
        _ => {
            let native = crate::snapshot::interpreted_head(head, kind)?;
            if native != head {
                unshadowed(native, scope)?;
            }
            let head = native;
            if let Some(literal) = word::captured_literal(head, kind, output.word(), inputs.len())?
            {
                return Ok(literal.smt());
            }
            if let Some(rank) = word::captured(head, kind)? {
                rank.check_result(
                    inputs.iter().map(Sort::word),
                    output.word(),
                    output == &Sort::Builtin("Bool"),
                )?;
                return Ok(rank.native.into());
            }
            if super::word::plain(head, kind, inputs, output)? {
                return Ok(head.into());
            }
            real::require_kind(head, kind, uses_real)?;
            let sort = output.smt()?;
            let inputs = inputs
                .iter()
                .map(Sort::smt)
                .collect::<Result<Vec<_>, _>>()?;
            if let Some(special) = real::special(head, kind, &sort, &inputs)? {
                return if special == real::QUOTIENT {
                    Ok("/".into())
                } else {
                    let (text, uses_division) =
                        real::smt_number(&special).ok_or("invalid captured Real numeral")?;
                    if uses_division {
                        unshadowed("/", scope)?;
                    }
                    Ok(text)
                };
            }
            if let Some(rank) = mixed::captured(head, kind)? {
                rank.check(&inputs, &sort)?;
                return Ok(rank.native.into());
            }
            let expected = interpreted_symbol(head, kind)?;
            if expected == head && logical_rank(head, &inputs, &sort)? {
                Ok(head.into())
            } else {
                Err(format!("invalid interpreted snapshot rank for '{head}'"))
            }
        }
    }
}

fn unshadowed(head: &str, scope: &[Binder<'_>]) -> Result<(), String> {
    if scope.iter().any(|(binder, _)| *binder == head) {
        Err(format!(
            "snapshot application '{head}' is hidden by a binder"
        ))
    } else {
        Ok(())
    }
}

fn interpreted_symbol(head: &str, kind: u64) -> Result<&str, String> {
    let expected = match kind {
        256 => "true",
        257 => "false",
        258 | 263 => "=",
        260 => "ite",
        261 => "and",
        262 => "or",
        265 => "not",
        266 => "=>",
        512 if integer(head) => head,
        514 => "<=",
        515 => ">=",
        516 => "<",
        517 => ">",
        518 => "+",
        521 => "*",
        _ if division::captured(head, kind)?.is_some() => head,
        _ => {
            return Err(format!(
                "unsupported typed snapshot symbol '{head}' of kind {kind}"
            ));
        }
    };
    Ok(expected)
}

fn variable<'a>(index: &Value, sort: &'a Value, scope: &[Binder<'a>]) -> Result<Term<'a>, String> {
    let index = index
        .as_u64()
        .and_then(|i| usize::try_from(i).ok())
        .ok_or("invalid snapshot variable index")?;
    let (name, bound) = scope
        .iter()
        .rev()
        .nth(index)
        .ok_or("unbound typed snapshot variable")?;
    if scope.iter().rev().take(index).any(|(n, _)| n == name) {
        return Err(format!(
            "captured binder '{name}' cannot be named under a shadowing binder"
        ));
    }
    let sort = Sort::read(sort, 0)?;
    if &sort != bound {
        return Err("snapshot variable sort differs from binder".into());
    }
    Ok((symbol(name)?, sort))
}

fn boolean((term, sort): Term<'_>) -> Result<String, String> {
    if sort == Sort::Builtin("Bool") {
        Ok(term)
    } else {
        Err("snapshot requires a Boolean term".into())
    }
}

fn quantifier<'a>(
    keyword: &str,
    binders: &'a Value,
    body: &'a Value,
    metadata: &'a Value,
    catalog: &mut Catalog<'a>,
    scope: &mut Vec<Binder<'a>>,
    depth: usize,
) -> Result<String, String> {
    let binders = array(binders)?;
    if binders.is_empty() {
        return Err("captured quantifier has no binders".into());
    }
    let outer = scope.len();
    let mut names = BTreeSet::new();
    let mut variables = Vec::new();
    for binder in binders {
        let [id, sort] = array(binder)? else {
            return Err("malformed snapshot binder".into());
        };
        let id = name(id)?;
        if !names.insert(id) {
            return Err(format!("duplicate snapshot binder '{id}'"));
        }
        let sort = Sort::read(sort, 0)?;
        catalog.sorts.record(&sort, None)?;
        variables.push(format!("({} {})", symbol(id)?, sort.smt()?));
        scope.push((id, sort));
    }
    let body = boolean(descend(body, catalog, scope, depth)?)?;
    let attrs = attributes(metadata, |term| {
        descend(term, catalog, scope, depth).map(|(text, _)| text)
    })?;
    scope.truncate(outer);
    let body = if attrs.is_empty() {
        body
    } else {
        format!("(! {body}{attrs})")
    };
    Ok(format!("({keyword} ({}) {body})", variables.join(" ")))
}

fn attr<'a>(attrs: &'a Map<String, Value>, key: &str) -> Result<&'a Value, String> {
    attrs
        .get(key)
        .ok_or_else(|| format!("missing snapshot quantifier attribute '{key}'"))
}

fn attributes<'a>(
    raw: &'a Value,
    mut term: impl FnMut(&'a Value) -> Result<String, String>,
) -> Result<String, String> {
    let attrs = raw
        .as_object()
        .filter(|attrs| attrs.len() == 5)
        .ok_or("malformed typed quantifier metadata")?;
    let mut output = String::new();
    for (key, target) in [("qid", "qid"), ("skid", "skolemid")] {
        let raw = attr(attrs, key)?;
        if !raw.is_null() {
            let id = identifier(raw)?;
            write!(output, " :{target} {id}").unwrap();
        }
    }
    let weight = attr(attrs, "weight")?
        .as_u64()
        .and_then(|n| u32::try_from(n).ok())
        .ok_or("invalid snapshot quantifier weight")?;
    if weight != 1 {
        write!(output, " :weight {weight}").unwrap();
    }
    for group in array(attr(attrs, "patterns")?)? {
        let terms = array(group)?
            .iter()
            .map(&mut term)
            .collect::<Result<Vec<_>, _>>()?;
        write!(output, " :pattern ({})", terms.join(" ")).unwrap();
    }
    for pattern in array(attr(attrs, "no_patterns")?)? {
        write!(output, " :no-pattern {}", term(pattern)?).unwrap();
    }
    Ok(output)
}

fn identifier(raw: &Value) -> Result<String, String> {
    if let Some(text) = raw.as_str() {
        return symbol(text);
    }
    let value = raw
        .as_object()
        .filter(|id| id.len() == 1)
        .and_then(|id| id.get("int"))
        .and_then(Value::as_u64)
        .and_then(|n| u32::try_from(n).ok())
        .ok_or("invalid snapshot quantifier identifier")?;
    // Z3's SMT reader accepts identifier values, rather than numeric symbol
    // objects. Keep the numeric identifier's visible spelling.
    symbol(&format!("#{value}"))
}
