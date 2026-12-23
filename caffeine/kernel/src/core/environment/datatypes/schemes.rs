//! R-SORT-02. Free datatype templates have positive fields. Inside a
//! recursive component every occurrence preserves the formal tuple.
use super::{Group, closure, sorts};
use crate::components;
use crate::syntax::Error;
use std::collections::BTreeSet;

pub(super) fn check(group: &Group<'_, '_>) -> Result<(), Error> {
    if group.declarations.iter().all(|data| data.params.is_empty()) {
        return Ok(());
    }
    let mut edges = vec![Vec::new(); group.declarations.len()];
    for (index, data) in group.declarations.iter().enumerate() {
        let mut dependencies = BTreeSet::new();
        for field in data.constructors.iter().flat_map(|ctor| &ctor.fields) {
            sorts::visit_sort(field, &mut |part| {
                if let Some(&member) = group.members.get(part.head) {
                    dependencies.insert(member);
                }
                true
            });
        }
        edges[index].extend(dependencies);
    }
    for component in components(&edges) {
        let first = group.declarations[component[0]];
        if component
            .iter()
            .any(|&i| group.declarations[i].params.len() != first.params.len())
        {
            return Err(first
                .pos
                .error("recursive datatype component must have a uniform sort arity"));
        }
        // Concrete dependencies of a generic scheme are acyclic across
        // this boundary. Their inhabitants are checked in the same transaction.
        if !first.params.is_empty() {
            check_component(group, &component)?;
        }
    }
    Ok(())
}

fn check_component(group: &Group<'_, '_>, members: &[usize]) -> Result<(), Error> {
    let pending: BTreeSet<_> = members
        .iter()
        .map(|&i| group.declarations[i].name)
        .collect();
    for &index in members {
        let data = group.declarations[index];
        for field in data.constructors.iter().flat_map(|ctor| &ctor.fields) {
            let uniform = sorts::visit_sort(field, &mut |part| {
                !pending.contains(part.head) || part.args == data.params
            });
            if !uniform {
                return Err(data
                    .pos
                    .error(format!("nonuniform recursive datatype field `{field}`")));
            }
        }
    }
    let params = group.declarations[members[0]].params;
    let roots = members
        .iter()
        .map(|&index| {
            let data = group.declarations[index];
            let key = sorts::key(data.name, params)
                .ok_or_else(|| data.pos.error("nested datatype expansion limit exceeded"))?;
            Ok((key, index))
        })
        .collect::<Result<Vec<_>, Error>>()?;
    closure::check(group, roots.into_iter())
}
