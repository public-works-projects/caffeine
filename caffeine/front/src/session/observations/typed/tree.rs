// These descriptions are projections of captures, separate from proof syntax.
// Keep exact trees in the event data even when their descriptions are abbreviated.
use crate::session::encode::source_term;
use serde_json::Value;

mod real;

const ITEMS: usize = 6;
const DEPTH: usize = 4;

pub(super) use super::super::roots;

pub(super) fn single(data: &Value) -> Option<&Value> {
    let [node] = roots(data)? else { return None };
    Some(node)
}

pub(super) fn items(mut values: impl Iterator<Item = Option<String>>) -> Option<String> {
    let mut terms = values.by_ref().take(ITEMS).collect::<Option<Vec<_>>>()?;
    if values.next().is_some() {
        terms.push("…".into());
    }
    Some(terms.join(", "))
}

fn symbol(value: &Value) -> Option<String> {
    if let Some(name) = value.as_str() {
        let plain = !name.is_empty()
            && name
                .chars()
                .all(|c| c.is_alphanumeric() || "_!.=<>+-*".contains(c));
        return Some(if plain {
            name.into()
        } else {
            value.to_string()
        });
    }
    Some(format!("#{}", value.get("int")?.as_i64()?))
}

fn term_symbol(value: &Value) -> Option<String> {
    if let Some(name) = value.as_str() {
        let source = source_term(name);
        if source != name {
            return Some(source.into());
        }
    }
    symbol(value)
}

fn head(value: &Value, kind: u64) -> Option<String> {
    match kind {
        49167 | 45102 | 2048..=2051 => term_symbol(value),
        _ => symbol(value),
    }
}

fn leaf(name: &Value, kind: u64, sort: &Value) -> Option<String> {
    if kind == 512 && sort == "Real" {
        real::numeral(name.as_str()?)
    } else {
        head(name, kind)
    }
}

fn call(kind: u64) -> &'static str {
    if kind == 523 {
        "divEuclid"
    } else {
        "remEuclid"
    }
}

fn division<'a>(
    name: &str,
    kind: u64,
    ty: &Value,
    args: &'a [Value],
) -> Option<(&'a Value, &'a Value)> {
    let [left, right] = args else { return None };
    (matches!((name, kind), ("div", 523) | ("mod", 525))
        && ty == "Int"
        && has_sort(left, "Int")
        && has_sort(right, "Int"))
    .then_some((left, right))
}

fn has_sort(node: &Value, expected: &str) -> bool {
    match node.as_array().map(Vec::as_slice) {
        Some([tag, _, _, sort, _]) if tag == "app" => sort == expected,
        Some([tag, _, sort]) if tag == "var" => sort == expected,
        _ => false,
    }
}

pub(super) fn sort(node: &Value) -> Option<String> {
    sort_at(node, DEPTH)
}

fn sort_at(node: &Value, depth: usize) -> Option<String> {
    if node.is_string() {
        return symbol(node);
    }
    if let Some(var) = node.get("var") {
        return Some(format!("'{}", symbol(var)?));
    }
    let name = symbol(node.get("sort").or_else(|| node.get("datatype"))?)?;
    match node.get("args") {
        None => Some(name),
        Some(args) if depth > 0 => {
            let args = items(args.as_array()?.iter().map(|arg| sort_at(arg, depth - 1)))?;
            Some(format!("{name}[{args}]"))
        }
        Some(_) => Some(format!("{name}[…]")),
    }
}

fn result(node: &Value) -> Option<String> {
    match node.as_array()?.as_slice() {
        [tag, _, kind, ty, _] if tag == "app" && kind.is_u64() => sort(ty),
        [tag, index, ty] if tag == "var" && index.is_u64() => sort(ty),
        [tag, _, _, _] if tag == "forall" || tag == "exists" => Some("Bool".into()),
        _ => None,
    }
}

pub(super) fn term(node: &Value) -> Option<String> {
    let expression = term_at(node, DEPTH)?;
    Some(format!("{expression}: {}", result(node)?))
}

pub(super) fn describe(node: &Value) -> Option<String> {
    if matches!(node.get(0)?.as_str()?, "forall" | "exists") {
        Quantifier::read(node)?.describe()
    } else {
        term(node)
    }
}

fn term_at(node: &Value, depth: usize) -> Option<String> {
    match node.as_array()?.as_slice() {
        [tag, name, kind, ty, args] if tag == "app" => {
            let kind = kind.as_u64()?;
            let args = args.as_array()?.as_slice();
            if args.is_empty() {
                return leaf(name, kind, ty);
            }
            let real_division = real::division(name, kind, ty, args);
            let name = head(name, kind)?;
            if depth == 0 {
                Some(format!("{name}(…)"))
            } else if let Some((left, right)) = real_division {
                Some(format!(
                    "({} / {})",
                    term_at(left, depth - 1)?,
                    term_at(right, depth - 1)?,
                ))
            } else if let Some((left, right)) = division(&name, kind, ty, args) {
                Some(format!(
                    "{}({}, {})",
                    call(kind),
                    term_at(left, depth - 1)?,
                    term_at(right, depth - 1)?,
                ))
            } else {
                let args =
                    items(args.iter().map(|arg| {
                        Some(format!("{}: {}", term_at(arg, depth - 1)?, result(arg)?))
                    }))?;
                Some(format!("{name}({args})"))
            }
        }
        // A substitution term may refer to enclosing binders absent from the capture.
        // Show its recorded index instead of tying it to a local binder by name.
        [tag, index, _] if tag == "var" => Some(format!("var[{}]", index.as_u64()?)),
        [tag, _, _, _] if tag == "forall" || tag == "exists" => {
            let quantifier = Quantifier::read(node)?;
            Some(format!("{} {{ … }}", quantifier.heading()?))
        }
        _ => None,
    }
}

fn binder(value: &Value) -> Option<String> {
    let [name, ty] = value.as_array()?.as_slice() else {
        return None;
    };
    Some(format!("{}: {}", term_symbol(name)?, sort(ty)?))
}

pub(super) struct Quantifier<'a> {
    name: String,
    binders: &'a [Value],
    body: &'a Value,
}

impl<'a> Quantifier<'a> {
    pub(super) fn read(node: &'a Value) -> Option<Self> {
        let [tag, binders, body, metadata] = node.as_array()?.as_slice() else {
            return None;
        };
        let tag = tag.as_str()?;
        if !matches!(tag, "forall" | "exists") {
            return None;
        }
        let name = match metadata.as_object()?.get("qid") {
            None | Some(Value::Null) => tag.to_owned(),
            Some(qid) => symbol(qid)?,
        };
        Some(Self {
            name,
            binders: binders.as_array()?,
            body,
        })
    }

    pub(super) fn binder(&self, index: usize) -> Option<String> {
        binder(self.binders.get(index)?)
    }

    fn heading(&self) -> Option<String> {
        Some(format!(
            "{}({})",
            self.name,
            items(self.binders.iter().map(binder))?
        ))
    }

    pub(super) fn describe(&self) -> Option<String> {
        let heading = self.heading()?;
        let ranks = ranks(self.body)?;
        if ranks.is_empty() {
            Some(heading)
        } else {
            Some(format!("{heading} · ranks {ranks}"))
        }
    }
}

fn ranks(body: &Value) -> Option<String> {
    let mut walk = vec![(body, 0)];
    let mut printed = Vec::new();
    let mut abbreviated = false;
    // Prefer application ranks over leaf constants and generic Boolean connectives.
    // Ranks are captured sorts, including sorts appearing only inside the body.
    while let Some((node, depth)) = walk.pop() {
        if printed.len() == ITEMS {
            abbreviated = true;
            break;
        }
        if depth > DEPTH {
            abbreviated = true;
            continue;
        }
        match node.as_array()?.as_slice() {
            [tag, name, kind, ty, args] if tag == "app" => {
                let kind = kind.as_u64()?;
                let args = args.as_array()?.as_slice();
                let name = head(name, kind)?;
                if !args.is_empty()
                    && !matches!(name.as_str(), "and" | "or" | "=>" | "not" | "ite" | "=")
                {
                    let rank = if division(&name, kind, ty, args).is_some() {
                        format!("{}(Int, Int) → Int", call(kind))
                    } else {
                        let domain = items(args.iter().map(result))?;
                        format!("{name}({domain}) → {}", sort(ty)?)
                    };
                    if !printed.contains(&rank) {
                        printed.push(rank);
                    }
                }
                abbreviated |= args.len() > ITEMS;
                walk.extend(args.iter().take(ITEMS).rev().map(|arg| (arg, depth + 1)));
            }
            [tag, _, nested, _] if tag == "forall" || tag == "exists" => {
                walk.push((nested, depth + 1))
            }
            [tag, index, ty] if tag == "var" && index.is_u64() => {
                sort(ty)?;
            }
            _ => return None,
        }
    }
    if abbreviated {
        printed.push("…".into());
    }
    Some(printed.join(", "))
}

// Keep ranks and sorts in the typed payload. The readable conflict uses
// Caffeine operators and explicitly groups all operands of mixed operations.
pub(super) fn arithmetic_term(node: &Value) -> Option<String> {
    arithmetic_at(node, 8)
}

fn arithmetic_at(node: &Value, depth: usize) -> Option<String> {
    let [tag, name, kind, ty, args] = node.as_array()?.as_slice() else {
        return term(node);
    };
    if tag != "app" {
        return None;
    }
    let kind = kind.as_u64()?;
    let args = args.as_array()?.as_slice();
    if args.is_empty() {
        return leaf(name, kind, ty);
    }
    if depth == 0 {
        return Some("…".into());
    }
    let render = |node| arithmetic_at(node, depth - 1);
    if let Some((left, right)) = real::division(name, kind, ty, args) {
        return Some(format!("({} / {})", render(left)?, render(right)?));
    }
    let name = head(name, kind)?;
    if let Some((left, right)) = division(&name, kind, ty, args) {
        return Some(format!(
            "{}({}, {})",
            call(kind),
            render(left)?,
            render(right)?
        ));
    }
    match (name.as_str(), kind, args) {
        ("-", 520, [one]) => Some(format!("-({})", render(one)?)),
        ("=" | "<" | ">" | "<=" | ">=" | "+" | "-" | "*", 258 | 514..=519 | 521, [_, _, ..]) => {
            let mut operands = args
                .iter()
                .take(ITEMS)
                .map(render)
                .collect::<Option<Vec<_>>>()?;
            if args.len() <= ITEMS
                && matches!((name.as_str(), kind), ("+", 518) | ("*", 521))
                && (ty == "Int" || ty == "Real")
                && args.iter().all(|arg| arg.get(3) == Some(ty))
            {
                // Match the source polynomial printer's variable order while
                // preserving coefficients, grouping and repeated operands.
                let mut positions = (0..args.len()).collect::<Vec<_>>();
                positions
                    .sort_by_cached_key(|&i| order_key(&args[i], &operands[i], kind, depth - 1));
                operands = positions
                    .into_iter()
                    .map(|i| std::mem::take(&mut operands[i]))
                    .collect();
            }
            if args.len() > ITEMS {
                operands.push("…".into());
            }
            Some(format!("({})", operands.join(&format!(" {name} "))))
        }
        _ => Some(format!("{name}({})", items(args.iter().map(render))?)),
    }
}

fn order_key(node: &Value, text: &str, operation: u64, depth: usize) -> (bool, String, String) {
    let constant = node[2] == 512;
    let key = if operation == 518 && node[2] == 521 && node[1] == "*" {
        node[4]
            .as_array()
            .filter(|args| args.len() <= ITEMS)
            .and_then(|args| {
                let mut factors = args
                    .iter()
                    .filter(|a| a[2] != 512)
                    .map(|a| arithmetic_at(a, depth.checked_sub(1)?))
                    .collect::<Option<Vec<_>>>()?;
                factors.sort();
                Some(factors.join(" * "))
            })
    } else {
        None
    };
    (
        if operation == 518 {
            constant
        } else {
            !constant
        },
        key.unwrap_or_else(|| text.into()),
        text.into(),
    )
}
