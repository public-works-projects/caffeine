use super::{
    Binder, Expr, Head, Id, Quant,
    declarations::{Signature, integer, logical_rank},
    division, mixed, original_symbol, original_term_symbol,
    parse::Read,
    real, word,
};
use caffeine_evidence::LIMIT;

pub(super) fn script(Read { signature, facts }: Read) -> Result<String, String> {
    for (head, rank) in &signature.ranks {
        let original = original_term_symbol(head)?;
        mixed::check_declared_name(&original)?;
        word::check_declared_name(&original)?;
        if !rank.inputs.is_empty()
            && rank.inputs.iter().all(|sort| sort == "Int")
            && division::head(&original).is_some()
        {
            return Err(format!(
                "snapshot function '{head}' collides with a native integer rank"
            ));
        }
        real::check_declared_name(
            &original,
            rank.output == "Real" || rank.inputs.iter().any(|s| s == "Real"),
        )?;
    }
    let mut script = String::new();
    for sort in signature.opaque_sorts() {
        line(
            &mut script,
            format!("(declare-sort {} 0)", sort_name(sort)?),
        )?;
    }
    signature.emit_datatypes(&mut script)?;
    for (name, rank) in signature.functions() {
        let inputs = rank
            .inputs
            .iter()
            .map(|s| sort_name(s))
            .collect::<Result<Vec<_>, _>>()?;
        let symbol = term_name(name)?;
        let output = sort_name(&rank.output)?;
        line(
            &mut script,
            format!("(declare-fun {symbol} ({}) {output})", inputs.join(" ")),
        )?;
    }
    for fact in &facts {
        let assertion = boolean(fact, &signature, &[])?;
        line(&mut script, format!("(assert {assertion})"))?;
    }
    Ok(script)
}

pub(super) fn line(script: &mut String, command: String) -> Result<(), String> {
    if script.len() + command.len() + 1 > LIMIT {
        return Err("reopened SMT snapshot exceeds the observation limit".into());
    }
    script.push_str(&command);
    script.push('\n');
    Ok(())
}

pub(super) fn sort_name(sort: &str) -> Result<String, String> {
    if matches!(sort, "Bool" | "Int" | "Real") {
        Ok(sort.into())
    } else if let Some(width) = word::source_sort(sort) {
        Ok(width.smt_sort())
    } else {
        source_name(sort)
    }
}

pub(super) fn source_name(name: &str) -> Result<String, String> {
    symbol(&original_symbol(name)?)
}

pub(super) fn term_name(name: &str) -> Result<String, String> {
    symbol(&original_term_symbol(name)?)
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
            Ok((term_name(&binding.name)?, binding.sort.clone()))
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
        let symbol = match signature.tester(head) {
            Some(ctor) => format!("(_ is {})", term_name(ctor)?),
            None => term_name(head)?,
        };
        (symbol, rank.output.clone())
    } else {
        builtin(head, &inputs, scope)?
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

fn builtin(head: &str, inputs: &[String], scope: &[Binder]) -> Result<(String, String), String> {
    if inputs.is_empty()
        && let Some(literal) = word::literal_head(head)
    {
        return Ok((literal.smt(), literal.width.source_sort()));
    }
    if let Some(rank) = word::by_internal(head) {
        let output = rank.check(inputs.iter().map(|ty| word::source_sort(ty)))?;
        unshadowed(rank.native, scope)?;
        let sort = output.map_or_else(|| "Bool".into(), word::Width::source_sort);
        return Ok((rank.native.into(), sort));
    }
    let (operator, sort) = if head == real::QUOTIENT && inputs == ["Real", "Real"] {
        ("/", "Real")
    } else if inputs.is_empty()
        && let Some((numeral, uses_division)) = real::smt_number(head)
    {
        if uses_division {
            unshadowed("/", scope)?;
        }
        return Ok((numeral, "Real".into()));
    } else if let Some(operator) = division::operator(head) {
        logical_rank(operator, inputs, "Int")?;
        (operator, "Int")
    } else if let Some(rank) = mixed::by_internal(head) {
        rank.check(inputs, rank.output)?;
        (rank.native, rank.output)
    } else {
        let sort = match head {
            "ite" => inputs
                .get(1)
                .ok_or("malformed snapshot conditional")?
                .as_str(),
            "+" | "*" => inputs.first().ok_or("malformed snapshot arithmetic")?,
            n if integer(n) => "Int",
            _ => "Bool",
        };
        if division::head(head).is_some() || !logical_rank(head, inputs, sort)? {
            return Err(format!("undeclared snapshot symbol '{head}'"));
        }
        (head, sort)
    };
    if !integer(operator) {
        unshadowed(operator, scope)?;
    }
    Ok((operator.into(), sort.into()))
}

fn unshadowed(operator: &str, scope: &[Binder]) -> Result<(), String> {
    for binder in scope {
        if original_term_symbol(&binder.name)? == operator {
            return Err(format!(
                "native snapshot operator '{operator}' is hidden by a binder"
            ));
        }
    }
    Ok(())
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
            term_name(&binding.name)?,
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
