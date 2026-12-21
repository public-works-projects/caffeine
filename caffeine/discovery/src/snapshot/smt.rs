use super::{
    Binder, Expr, Head, Id, Quant,
    declarations::{Signature, integer, logical_rank},
    original_symbol,
    parse::{Fact, Read},
};
use caffeine_evidence::LIMIT;

pub(super) fn script(Read { signature, facts }: Read) -> Result<String, String> {
    let mut script = String::new();
    for sort in signature.opaque_sorts() {
        line(
            &mut script,
            format!("(declare-sort {} 0)", sort_name(sort)?),
        )?;
    }
    for (name, rank) in signature.functions() {
        let inputs = rank
            .inputs
            .iter()
            .map(|s| sort_name(s))
            .collect::<Result<Vec<_>, _>>()?;
        let symbol = source_name(name)?;
        let output = sort_name(&rank.output)?;
        line(
            &mut script,
            format!("(declare-fun {symbol} ({}) {output})", inputs.join(" ")),
        )?;
    }
    for fact in facts {
        match fact {
            Fact::Clause(clause) => {
                let term = boolean(&clause.expand(), &signature, &[])?;
                line(&mut script, format!("(assert {term})"))?;
            }
            Fact::Rule(head, body) => {
                let quant = Quant {
                    head,
                    body: body.expand(),
                };
                let term = quantifier(&quant, &signature, &[])?;
                line(&mut script, format!("(assert {term})"))?;
            }
            Fact::Group {
                negative,
                guard,
                members,
            } => {
                let guard = boolean(&guard, &signature, &[])?;
                let guard = if negative {
                    format!("(not {guard})")
                } else {
                    guard
                };
                for member in members {
                    let assertion = boolean(&member, &signature, &[])?;
                    line(&mut script, format!("(assert (or {guard} {assertion}))"))?;
                }
            }
        }
    }
    Ok(script)
}

fn line(script: &mut String, command: String) -> Result<(), String> {
    if script.len() + command.len() + 1 > LIMIT {
        return Err("reopened SMT snapshot exceeds the observation limit".into());
    }
    script.push_str(&command);
    script.push('\n');
    Ok(())
}

fn sort_name(sort: &str) -> Result<String, String> {
    if matches!(sort, "Bool" | "Int") {
        Ok(sort.into())
    } else {
        source_name(sort)
    }
}

fn source_name(name: &str) -> Result<String, String> {
    symbol(&original_symbol(name)?)
}

fn symbol(name: &str) -> Result<String, String> {
    if name.is_empty() || name.contains(['|', '\\']) || name.chars().any(char::is_control) {
        return Err(format!(
            "snapshot symbol {name:?} cannot be written in SMT-LIB"
        ));
    }
    let first = name.as_bytes()[0];
    if (first.is_ascii_alphabetic() || first == b'_')
        && name
            .bytes()
            .all(|ch| ch.is_ascii_alphanumeric() || matches!(ch, b'_' | b'!'))
        && !matches!(
            name,
            "_" | "let" | "forall" | "exists" | "match" | "as" | "par" | "assert"
        )
    {
        Ok(name.into())
    } else {
        Ok(format!("|{name}|"))
    }
}

fn term(expr: &Expr, signature: &Signature, scope: &[Binder]) -> Result<(String, String), String> {
    match expr {
        Expr::Bound(index) => {
            let binding = scope
                .iter()
                .rev()
                .nth(*index)
                .ok_or("unbound snapshot variable")?;
            Ok((source_name(&binding.name)?, binding.sort.clone()))
        }
        Expr::Quant(quant) => Ok((quantifier(quant, signature, scope)?, "Bool".into())),
        Expr::App(head, args) => application(head, args, signature, scope),
    }
}

fn boolean(expr: &Expr, signature: &Signature, scope: &[Binder]) -> Result<String, String> {
    let (expression, sort) = term(expr, signature, scope)?;
    if sort != "Bool" {
        return Err(format!("snapshot requires a Boolean term, found '{sort}'"));
    }
    Ok(expression)
}

fn application(
    head: &str,
    args: &[Expr],
    signature: &Signature,
    scope: &[Binder],
) -> Result<(String, String), String> {
    let (args, inputs): (Vec<_>, Vec<_>) = args
        .iter()
        .map(|a| term(a, signature, scope))
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .unzip();
    let (symbol, sort) = if let Some(rank) = signature.ranks.get(head) {
        if inputs != rank.inputs {
            return Err(format!("ill-sorted snapshot application '{head}'"));
        }
        (source_name(head)?, rank.output.clone())
    } else {
        let sort = match head {
            "ite" => inputs
                .get(1)
                .ok_or("malformed snapshot conditional")?
                .as_str(),
            "+" | "*" => "Int",
            n if integer(n) => "Int",
            _ => "Bool",
        };
        if !logical_rank(head, &inputs, sort)? {
            return Err(format!("undeclared snapshot symbol '{head}'"));
        }
        (head.into(), sort.into())
    };
    let output = if !args.is_empty() {
        format!("({symbol} {})", args.join(" "))
    } else {
        // The pinned Z3 scanner reads -1 as a signed numeral. `(- 1)`
        // would instead capture a unary subtraction application.
        symbol
    };
    Ok((output, sort))
}

fn quantifier(quant: &Quant, signature: &Signature, parents: &[Binder]) -> Result<String, String> {
    let head = &quant.head;
    let mut scope = parents.to_vec();
    let mut binders = Vec::new();
    for binding in &head.binders {
        signature.check_sort(&binding.sort)?;
        if scope[parents.len()..]
            .iter()
            .any(|b| b.name == binding.name)
        {
            return Err(format!(
                "duplicate binder '{}' in snapshot quantifier",
                binding.name
            ));
        }
        binders.push(format!(
            "({} {})",
            source_name(&binding.name)?,
            sort_name(&binding.sort)?
        ));
        scope.push(binding.clone());
    }
    let body = boolean(&quant.body, signature, &scope)?;
    let attrs = attributes(head, signature, &scope)?;
    let body = if attrs.is_empty() {
        body
    } else {
        format!("(! {body}{attrs})")
    };
    let keyword = if head.universal { "forall" } else { "exists" };
    Ok(format!("({keyword} ({}) {body})", binders.join(" ")))
}

fn attributes(head: &Head, signature: &Signature, scope: &[Binder]) -> Result<String, String> {
    let mut attrs = String::new();
    for (key, id) in [("qid", &head.qid), ("skolemid", &head.skid)] {
        if let Some(id) = id {
            let raw = match id {
                Id::Name(raw) => raw.clone(),
                Id::Number(value) => format!("#{value}"),
            };
            attrs.push_str(&format!(" :{key} {}", symbol(&raw)?));
        }
    }
    let weight =
        u32::try_from(head.weight).map_err(|_| "snapshot weight exceeds Z3's unsigned range")?;
    if weight != 1 {
        attrs.push_str(&format!(" :weight {weight}"));
    }
    for pattern in &head.patterns {
        let terms = pattern
            .iter()
            .map(|p| term(p, signature, scope).map(|(term, _)| term))
            .collect::<Result<Vec<_>, _>>()?;
        attrs.push_str(&format!(" :pattern ({})", terms.join(" ")));
    }
    for pattern in &head.no_patterns {
        let (pattern, _) = term(pattern, signature, scope)?;
        attrs.push_str(&format!(" :no-pattern {pattern}"));
    }
    Ok(attrs)
}
