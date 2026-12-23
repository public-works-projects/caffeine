//! R-SORT-02. [BarrettEtAlSMTLIB27] Barrett, Fontaine and Tinelli,
//! The SMT-LIB Standard 2.7 (2026), §4.2.3 and Def. 9. Mark a carrier
//! when some constructor's fields are inhabited. For nested positive
//! datatypes apply this to the closed graph of specialized field sorts.
//! [Gunter1992] Gunter, Why We Can't Have SML Style Datatype Declarations
//! in HOL (1992), §5. Treat the tree and its applied list as a mutual family.
use super::{Group, sorts};
use crate::syntax::{Applied, Constructor, Error, Pos};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

const APPLIED_INSTANCES: usize = 512;
const EXPANSION_BYTES: usize = 8 * 1024 * 1024;

struct Node<'a> {
    sort: String,
    constructors: Cow<'a, [Constructor]>,
    pos: Pos,
}

struct Graph<'a> {
    nodes: Vec<Node<'a>>,
    indices: BTreeMap<String, usize>,
    pending: BTreeSet<&'a str>,
    applied: usize,
    bytes: usize,
}

pub(super) fn check(
    group: &Group<'_, '_>,
    roots: impl Iterator<Item = (String, usize)>,
) -> Result<(), Error> {
    let mut graph = Graph {
        nodes: Vec::new(),
        indices: BTreeMap::new(),
        pending: BTreeSet::new(),
        applied: APPLIED_INSTANCES,
        bytes: EXPANSION_BYTES,
    };
    for (sort, index) in roots {
        let data = &group.declarations[index];
        graph.pending.insert(data.name);
        graph.add(group, sort, data.pos)?;
    }
    let mut index = 0;
    while index < graph.nodes.len() {
        graph.expand(group, index)?;
        index += 1;
    }
    graph.require_inhabitants()
}

impl<'a> Graph<'a> {
    fn add(&mut self, group: &'a Group<'_, '_>, sort: String, pos: Pos) -> Result<(), Error> {
        let (constructors, params) = group
            .template(Applied::owner(&sort))
            .ok_or_else(|| pos.error(format!("unknown datatype `{sort}`")))?;
        let constructors = if params.is_empty() {
            Cow::Borrowed(constructors)
        } else {
            let limit = || pos.error("nested datatype expansion limit exceeded");
            self.applied = self.applied.checked_sub(1).ok_or_else(limit)?;
            let actual = Applied::parse(&sort).ok_or_else(limit)?;
            let expanded = sorts::instantiate(constructors, params, &actual).ok_or_else(limit)?;
            for ctor in &expanded {
                self.bytes = self
                    .bytes
                    .checked_sub(ctor.name.len() + 1)
                    .ok_or_else(limit)?;
                for field in &ctor.fields {
                    self.bytes = self.bytes.checked_sub(field.len() + 1).ok_or_else(limit)?;
                }
            }
            Cow::Owned(expanded)
        };
        self.indices.insert(sort.clone(), self.nodes.len());
        self.nodes.push(Node {
            sort,
            constructors,
            pos,
        });
        Ok(())
    }

    fn expand(&mut self, group: &'a Group<'_, '_>, index: usize) -> Result<(), Error> {
        let pos = self.nodes[index].pos;
        for c in 0..self.nodes[index].constructors.len() {
            for f in 0..self.nodes[index].constructors[c].fields.len() {
                let field = &self.nodes[index].constructors[c].fields[f];
                if !self.indices.contains_key(field) && self.involved(field) {
                    self.add(group, field.clone(), pos)?;
                }
            }
        }
        Ok(())
    }

    fn involved(&self, sort: &str) -> bool {
        if !sort.contains('[') {
            return self.pending.contains(sort);
        }
        // An old template instantiated at a pending carrier is not a seed.
        // Walk all actuals, even when the outer constructor is already admitted.
        !sorts::visit_sort(sort, &mut |part| !self.pending.contains(part.head))
    }

    fn require_inhabitants(&self) -> Result<(), Error> {
        let mut dependents = vec![Vec::new(); self.nodes.len()];
        let mut clauses = Vec::new();
        let mut ready = Vec::new();
        for (index, node) in self.nodes.iter().enumerate() {
            for ctor in node.constructors.iter() {
                let mut count = 0;
                for field in &ctor.fields {
                    if let Some(&field_sort) = self.indices.get(field) {
                        dependents[field_sort].push(clauses.len());
                        count += 1;
                    }
                }
                if count == 0 {
                    ready.push(index);
                }
                clauses.push((index, count));
            }
        }
        let mut inhabited = vec![false; self.nodes.len()];
        while let Some(sort) = ready.pop() {
            if std::mem::replace(&mut inhabited[sort], true) {
                continue;
            }
            for &clause in &dependents[sort] {
                let (result, count) = &mut clauses[clause];
                *count -= 1;
                if *count == 0 {
                    ready.push(*result);
                }
            }
        }
        if let Some(index) = inhabited.iter().position(|&available| !available) {
            let Node { sort, pos, .. } = &self.nodes[index];
            let reason = if self.nodes.len() == 1 {
                "needs a constructor with no recursive fields"
            } else {
                "has no finite constructor inhabitant"
            };
            return Err(pos.error(format!("datatype `{sort}` {reason}")));
        }
        Ok(())
    }
}
