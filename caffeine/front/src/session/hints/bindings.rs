use super::{BTreeMap, BTreeSet, Order, SExpr};

pub(super) fn symbol<'a>(node: &SExpr<'a>) -> Option<&'a str> {
    let atom = node.atom()?;
    Some(
        atom.strip_prefix('|')
            .and_then(|s| s.strip_suffix('|'))
            .unwrap_or(atom),
    )
}

// NNF creates declarations in reverse order. Join on both qid and binder
// and ignore partial or ambiguous records, leaving the actual trace intact.
pub(super) fn ordered<'a>(
    events: &'a [String],
    prefix: &str,
    order: &Order,
) -> Vec<(&'a str, Vec<SExpr<'a>>)> {
    let mut ambiguous = BTreeSet::new();
    let mut groups = BTreeMap::<&str, BTreeMap<&str, SExpr>>::new();
    for raw in events
        .iter()
        .filter_map(|e| e.strip_prefix(prefix))
        .take(96)
    {
        let Ok(SExpr::List(mut args)) = SExpr::parse(raw) else {
            continue;
        };
        let [head, binder, _] = args.as_slice() else {
            continue;
        };
        if let (Some(n), Some(b)) = (symbol(head), symbol(binder))
            && order.contains_key(n)
        {
            let records = groups.entry(n).or_default();
            let term = args.pop().unwrap();
            if records.get(b).is_some_and(|prior| prior != &term) {
                ambiguous.insert(n);
            }
            records.insert(b, term);
        }
    }
    groups
        .into_iter()
        .filter_map(|(n, mut bindings)| {
            if ambiguous.contains(n) {
                return None;
            }
            let terms = order[n]
                .iter()
                .map(|b| bindings.remove(b.as_str()))
                .collect::<Option<Vec<_>>>()?;
            (!terms.is_empty() && bindings.is_empty()).then_some((n, terms))
        })
        .collect()
}
