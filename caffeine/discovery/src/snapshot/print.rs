mod expr;

use super::{Expr, Id, Quant, Snapshot};
use std::fmt::Write;

pub(super) fn snapshot(snapshot: &Snapshot, compact: bool) -> Result<String, String> {
    let mut output = snapshot.signature.source();
    if !output.is_empty() {
        output.push('\n');
    }
    output.push_str("theorem {\n");
    let mut names = snapshot.signature.names();
    let mut remaining = snapshot.facts.as_slice();
    while let Some((fact, tail)) = remaining.split_first() {
        if compact && let Some(count) = group(&mut output, remaining)? {
            remaining = &remaining[count..];
            continue;
        }
        if let Expr::Quant(quant) = fact
            && quant.head.universal
            && let Some(Id::Name(label)) = &quant.head.qid
            && super::name(label)
            && names.insert(label.clone())
        {
            rule(&mut output, label, quant, compact)?;
        } else {
            writeln!(output, "    {}", clause(fact, &[], compact)?).unwrap();
        }
        remaining = tail;
    }
    output.push_str("\n    show false\n}\n");
    Ok(output)
}

fn rule(output: &mut String, label: &str, quant: &Quant, compact: bool) -> Result<(), String> {
    let head = &quant.head;
    let binders = expr::binders(&head.binders);
    let meta = expr::scalar_metadata(head, false);
    let scope = &head.binders;
    writeln!(output, "    rule {label}({binders}){meta} {{").unwrap();
    writeln!(output, "        {}", clause(&quant.body, scope, compact)?).unwrap();
    for pattern in &head.patterns {
        let text = expr::sequence(pattern, scope)?;
        if text.is_empty() {
            output.push_str("        trigger ()\n");
        } else {
            writeln!(output, "        trigger {text}").unwrap();
        }
    }
    for pattern in &head.no_patterns {
        let text = expr::text(pattern, scope)?;
        writeln!(output, "        no_pattern {text}").unwrap();
    }
    output.push_str("    }\n");
    Ok(())
}

fn clause(fact: &Expr, scope: &[super::Binder], compact: bool) -> Result<String, String> {
    if compact && let Some(args) = fact.operands("or") {
        let mut positives = args.iter().filter(|x| x.negative().is_none());
        if let Some(head) = positives.next()
            && positives.next().is_none()
            && args.len() > 1
        {
            let conditions = args
                .iter()
                .filter_map(Expr::negative)
                .map(|arg| expr::text(arg, scope))
                .collect::<Result<Vec<_>, _>>()?;
            return Ok(format!(
                "{} if {}",
                expr::text(head, scope)?,
                conditions.join(", ")
            ));
        }
    }
    expr::text(fact, scope)
}

fn binary_or(fact: &Expr) -> Option<(&Expr, &Expr)> {
    match fact.operands("or")? {
        [a, b] => Some((a, b)),
        _ => None,
    }
}

fn member<'a>(fact: &'a Expr, shared: &Expr) -> Option<&'a Expr> {
    let (a, b) = binary_or(fact)?;
    if a == shared {
        Some(b)
    } else if b == shared {
        Some(a)
    } else {
        None
    }
}

fn group(output: &mut String, facts: &[Expr]) -> Result<Option<usize>, String> {
    let Some((a, b)) = binary_or(&facts[0]) else {
        return Ok(None);
    };
    let mut choices = [a, b];
    if a.negative().is_none() && b.negative().is_some() {
        choices.swap(0, 1);
    }
    for shared in choices {
        let members: Vec<_> = facts
            .iter()
            .map_while(|item| member(item, shared))
            .collect();
        if members.len() < 2 {
            continue;
        }
        let (keyword, guard) = shared.negative().map_or(("unless", shared), |x| ("if", x));
        writeln!(output, "    {keyword} {} {{", expr::text(guard, &[])?).unwrap();
        for fact in &members {
            writeln!(output, "        {}", expr::text(fact, &[])?).unwrap();
        }
        output.push_str("    }\n");
        return Ok(Some(members.len()));
    }
    Ok(None)
}
