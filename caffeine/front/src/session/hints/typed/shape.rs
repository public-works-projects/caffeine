use super::{MAX_ARITY, Value};
use std::collections::BTreeMap;

pub(super) fn expression(capture: &Value) -> Option<&Value> {
    match capture.as_array()?.as_slice() {
        [root] | [root, Value::Object(_)] if root.is_array() => Some(root),
        _ => None,
    }
}

pub(super) struct Quantifier<'a> {
    pub tag: &'a str,
    pub binders: &'a [Value],
    body: &'a Value,
    metadata: &'a Value,
}

impl<'a> Quantifier<'a> {
    pub fn read(tree: &'a Value) -> Option<Self> {
        let [tag, binders, body, metadata] = tree.as_array()?.as_slice() else {
            return None;
        };
        let tag = tag.as_str()?;
        let binders = binders.as_array()?;
        (matches!(tag, "forall" | "exists")
            && !binders.is_empty()
            && binders.len() <= MAX_ARITY
            && metadata.is_object())
        .then_some(Self {
            tag,
            binders,
            body,
            metadata,
        })
    }

    pub fn qid(&self) -> Option<&'a str> {
        self.metadata.get("qid")?.as_str()
    }
}

pub(super) struct Application<'a> {
    pub name: &'a str,
    pub kind: u64,
    pub sort: &'a Value,
    pub args: &'a [Value],
}

impl<'a> Application<'a> {
    pub fn read(tree: &'a Value) -> Option<Self> {
        let [tag, name, kind, sort, args] = tree.as_array()?.as_slice() else {
            return None;
        };
        let args = args.as_array()?;
        if tag != "app" || args.len() > MAX_ARITY {
            return None;
        }
        Some(Self {
            name: name.as_str()?,
            kind: kind.as_u64()?,
            sort,
            args,
        })
    }
}

pub(super) fn binder(node: &Value) -> Option<(&str, &Value)> {
    let [name, sort] = node.as_array()?.as_slice() else {
        return None;
    };
    Some((name.as_str()?, sort))
}

pub(super) fn ground_name(sort: &Value) -> Option<(&str, bool)> {
    if let Some(name) = sort.as_str() {
        return Some((name, false));
    }
    let object = sort.as_object()?;
    if object.len() == 1 {
        return Some((object.get("datatype")?.as_str()?, true));
    }
    None
}

fn variable(sort: &Value) -> Option<&str> {
    let object = sort.as_object()?;
    if object.len() == 1 {
        return object.get("var")?.as_str();
    }
    None
}

pub(super) struct Substitution<'a>(BTreeMap<&'a str, &'a Value>);

impl<'a> Substitution<'a> {
    pub fn read(pairs: &'a Value, formals: &[String]) -> Option<Self> {
        let pairs = pairs.as_array()?;
        if formals.is_empty() || pairs.len() != formals.len() || pairs.len() > MAX_ARITY {
            return None;
        }
        let mut bindings = BTreeMap::new();
        for pair in pairs {
            let [key, value] = pair.as_array()?.as_slice() else {
                return None;
            };
            if bindings.insert(variable(key)?, value).is_some() {
                return None;
            }
        }
        formals
            .iter()
            .all(|formal| bindings.contains_key(formal.as_str()))
            .then_some(Self(bindings))
    }

    pub fn actual(&self, key: &str) -> Option<&Value> {
        self.resolve(self.0.get(key)?)
    }

    fn resolve<'s>(&'s self, mut sort: &'s Value) -> Option<&'s Value> {
        // The native substitution may have variable-to-variable chains.
        for _ in 0..=self.0.len() {
            match variable(sort) {
                Some(key) => sort = self.0.get(key)?,
                None => return ground_name(sort).map(|_| sort),
            }
        }
        None
    }

    fn same_sort(&self, original: &Value, instance: &Value) -> bool {
        self.resolve(original) == Some(instance)
    }

    pub fn specializes(&self, original: &Value, instance: &Value, depth: usize) -> bool {
        let Some(depth) = depth.checked_sub(1) else {
            return false;
        };
        if let (Some(a), Some(b)) = (Application::read(original), Application::read(instance)) {
            return a.name == b.name
                && a.kind == b.kind
                && self.same_sort(a.sort, b.sort)
                && a.args.len() == b.args.len()
                && a.args
                    .iter()
                    .zip(b.args)
                    .all(|(x, y)| self.specializes(x, y, depth));
        }
        if let (Some(a), Some(b)) = (Quantifier::read(original), Quantifier::read(instance)) {
            return self.quantifier(&a, &b, depth);
        }
        if let (Some((a, s)), Some((b, t))) = (bound(original), bound(instance)) {
            return a == b && self.same_sort(s, t);
        }
        false
    }

    fn quantifier(&self, a: &Quantifier<'_>, b: &Quantifier<'_>, depth: usize) -> bool {
        // Only logical structure and native binder identity matter here.
        // Trigger inference can annotate the schematic form before specialization.
        a.tag == b.tag
            && a.metadata.get("qid") == b.metadata.get("qid")
            && a.binders.len() == b.binders.len()
            && a.binders.iter().zip(b.binders).all(|(x, y)| {
                matches!((binder(x), binder(y)), (Some((n, s)), Some((m, t))) if n == m && self.same_sort(s, t))
            })
            && self.specializes(a.body, b.body, depth)
    }
}

fn bound(node: &Value) -> Option<(u64, &Value)> {
    let [tag, index, sort] = node.as_array()?.as_slice() else {
        return None;
    };
    (tag == "var").then_some((index.as_u64()?, sort))
}
