mod expr;

use super::{Expr, Id, Quant, Snapshot};
use std::fmt::Write;

pub(super) fn snapshot(snapshot: &Snapshot) -> Result<String, String> {
    let mut output = snapshot.signature.source();
    if !output.is_empty() {
        output.push('\n');
    }
    output.push_str("theorem {\n");
    let mut names = snapshot.signature.names();
    for fact in &snapshot.facts {
        if let Expr::Quant(quant) = fact
            && quant.head.universal
            && let Some(Id::Name(label)) = &quant.head.qid
            && super::name(label)
            && names.insert(label.clone())
        {
            rule(&mut output, label, quant)?;
        } else {
            writeln!(output, "    {}", expr::text(fact, &[])?).unwrap();
        }
    }
    output.push_str("\n    show false\n}\n");
    Ok(output)
}

fn rule(output: &mut String, label: &str, quant: &Quant) -> Result<(), String> {
    let head = &quant.head;
    let binders = expr::binders(&head.binders);
    let meta = expr::scalar_metadata(head, false);
    let scope = &head.binders;
    writeln!(output, "    rule {label}({binders}){meta} {{").unwrap();
    writeln!(output, "        {}", expr::text(&quant.body, scope)?).unwrap();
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
