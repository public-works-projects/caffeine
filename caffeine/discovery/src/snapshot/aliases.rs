use super::{ALIAS_PREFIX, Expr, Head, original_symbol, original_term_symbol, parse::Read};
use std::collections::BTreeSet;

pub(super) fn report(read: Read) -> Result<Vec<String>, String> {
    let mut names = read.signature.names();
    for fact in &read.facts {
        expression(fact, &mut names);
    }
    names
        .into_iter()
        .filter(|s| s.starts_with(ALIAS_PREFIX))
        .map(|name| {
            let original = original_symbol(&name).or_else(|_| original_term_symbol(&name))?;
            Ok(format!("{name} represents {original:?}"))
        })
        .collect()
}

fn binders(head: &Head, names: &mut BTreeSet<String>) {
    names.extend(head.binders.iter().map(|binder| binder.name.clone()));
    for item in head.patterns.iter().flatten().chain(&head.no_patterns) {
        expression(item, names);
    }
}

fn expression(term: &Expr, names: &mut BTreeSet<String>) {
    match term {
        Expr::Quant(quant) => {
            binders(&quant.head, names);
            expression(&quant.body, names);
        }
        Expr::App(_, args) => {
            for arg in args {
                expression(arg, names);
            }
        }
        Expr::Bound(_) => (),
    }
}
