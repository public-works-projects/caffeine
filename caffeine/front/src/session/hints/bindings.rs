use super::{BTreeMap, Order, SExpr, Search};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    Requested,
    Der,
    Skolem,
}

pub(super) struct Evidence<'a> {
    pub index: usize,
    pub kind: Kind,
    pub fact: &'a str,
    pub binder: Option<&'a str>,
    pub terms: Vec<SExpr<'a>>,
}

pub(super) struct Group<'a, 'trace> {
    pub fact: &'a str,
    pub terms: Vec<&'trace SExpr<'a>>,
    pub events: Vec<usize>,
}

pub(super) fn symbol<'a>(node: &SExpr<'a>) -> Option<&'a str> {
    let atom = node.atom()?;
    Some(
        atom.strip_prefix('|')
            .and_then(|s| s.strip_suffix('|'))
            .unwrap_or(atom),
    )
}

pub(super) fn decode(index: usize, raw: &str) -> Result<Option<Evidence<'_>>, &'static str> {
    let (tag, data) = raw.split_once(' ').unwrap_or((raw, ""));
    if data.starts_with('{') && matches!(tag, "requested" | "skolem" | "der" | "specialize") {
        return Err("sort_application_not_yet_supported");
    }
    let kind = match tag {
        "requested" => Kind::Requested,
        "der" => Kind::Der,
        "skolem" => Kind::Skolem,
        _ => return Ok(None),
    };
    let Ok(SExpr::List(mut parts)) = SExpr::parse(data) else {
        return Err("invalid_event");
    };
    let fact = parts.first().and_then(symbol).ok_or("invalid_event")?;
    parts.remove(0);
    let binder = if kind == Kind::Requested {
        None
    } else {
        if parts.len() != 2 {
            return Err("invalid_event");
        }
        Some(symbol(&parts.remove(0)).ok_or("invalid_event")?)
    };
    Ok(Some(Evidence {
        index,
        kind,
        fact,
        binder,
        terms: parts,
    }))
}

#[derive(Default)]
struct Substitutions<'a, 'trace> {
    bindings: BTreeMap<&'a str, &'trace SExpr<'a>>,
    ambiguous: bool,
    events: Vec<usize>,
}

impl<'a, 'trace> Substitutions<'a, 'trace> {
    fn record(&mut self, binder: &'a str, item: &'trace Evidence<'a>, search: &mut Search) {
        let term = &item.terms[0];
        if let Some(old) = self.bindings.insert(binder, term) {
            if old == term {
                search.unused([item.index], "duplicate");
                return;
            }
            self.ambiguous = true;
        }
        self.events.push(item.index);
    }

    fn complete(mut self, binders: &[String]) -> Result<Vec<&'trace SExpr<'a>>, &'static str> {
        if self.ambiguous {
            return Err("ambiguous_bindings");
        }
        let terms = binders
            .iter()
            .map(|b| self.bindings.remove(b.as_str()))
            .collect::<Option<Vec<_>>>();
        match terms {
            Some(terms) if !terms.is_empty() && self.bindings.is_empty() => Ok(terms),
            _ => Err("incomplete_bindings"),
        }
    }
}

// NNF creates declarations in reverse order. Bind to the emitted qid and
// binder name, retaining every raw index even when the group cannot be joined.
pub(super) fn ordered<'a, 'trace>(
    trace: &'trace [Evidence<'a>],
    kind: Kind,
    order: &Order,
    search: &mut Search,
) -> Vec<Group<'a, 'trace>> {
    let mut groups = BTreeMap::<&str, Substitutions>::new();
    for item in trace.iter().filter(|item| item.kind == kind) {
        if let Some(binder) = item.binder.filter(|_| order.contains_key(item.fact)) {
            groups
                .entry(item.fact)
                .or_default()
                .record(binder, item, search);
        } else {
            search.untranslatable([item.index], "binder_order_unavailable");
        }
    }
    groups
        .into_iter()
        .filter_map(|(fact, mut group)| {
            let events = std::mem::take(&mut group.events);
            match group.complete(&order[fact]) {
                Ok(terms) => Some(Group {
                    fact,
                    terms,
                    events,
                }),
                Err(reason) => {
                    search.untranslatable(events, reason);
                    None
                }
            }
        })
        .collect()
}
