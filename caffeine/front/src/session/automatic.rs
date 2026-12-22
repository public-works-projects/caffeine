//! Generate ordinary, editable block arms. Replay has no automatic induction rule.
use super::parse;
use caffeine_kernel::syntax::{Constructor, DeclKind, ProofKind};
use std::collections::BTreeSet;

fn names(used: &mut BTreeSet<String>, prefix: &str, count: usize) -> Vec<String> {
    (1..)
        .map(|i| format!("{prefix}{i}"))
        .filter(|n| used.insert(n.clone()))
        .take(count)
        .collect()
}

fn arm(c: &Constructor, sort: &str, indent: &str, used: &mut BTreeSet<String>) -> String {
    let fields = names(used, "field", c.fields.len());
    let ihs = names(
        used,
        "ih",
        c.fields.iter().filter(|s| s.as_str() == sort).count(),
    );
    let mut label = c.name.clone();
    if !fields.is_empty() {
        label.push_str(&format!("({})", fields.join(", ")));
    }
    if !ihs.is_empty() {
        label.push_str(&format!(" with {}", ihs.join(", ")));
    }
    format!("{indent}    {label} {{\n{indent}        close\n{indent}    }}\n")
}

pub fn scaffold(source: &str, selected: Option<&str>, variable: &str) -> Result<String, String> {
    let doc = parse(source)?;
    let mut targets = doc.decls.iter().filter(|d| {
        matches!(d.kind, DeclKind::Theorem { .. }) && selected.is_none_or(|s| d.name == s)
    });
    let (Some(d), None) = (targets.next(), targets.next()) else {
        return Err("Select one theorem for induction".into());
    };
    let DeclKind::Theorem { params, proof, .. } = &d.kind else {
        unreachable!()
    };
    if !matches!(&proof.kind,ProofKind::Close{uses,arithmetic,..} if uses.is_empty() && arithmetic.is_empty())
    {
        return Err("Induction needs a direct goal without proof lines".into());
    }
    let mut choices = params
        .iter()
        .filter(|p| variable == "auto" || p.name == variable)
        .filter_map(|p| {
            let decl = doc.decls.iter().find(|d| d.name == p.sort)?;
            if let DeclKind::Data(ctors) = &decl.kind {
                Some((p, ctors))
            } else {
                None
            }
        });
    let (Some((param, ctors)), None) = (choices.next(), choices.next()) else {
        return Err("Induction needs one unambiguous datatype parameter. Use --induct NAME".into());
    };
    let slot = doc
        .slots
        .iter()
        .find(|s| s.theorem == d.name)
        .ok_or("Missing direct proof slot")?;
    let mut used = source
        .split(|c: char| !c.is_alphanumeric() && c != '_' && c != '!')
        .map(String::from)
        .collect();
    let indent = &slot.indent;
    let mut text = format!("\n{indent}induction {} {{\n", param.name);
    for c in ctors {
        text.push_str(&arm(c, &param.sort, indent, &mut used));
    }
    text.push_str(&format!("{indent}}}\n"));
    let mut out = source.to_owned();
    out.replace_range(slot.insert..slot.body_end, &text);
    parse(&out)?;
    Ok(out)
}
