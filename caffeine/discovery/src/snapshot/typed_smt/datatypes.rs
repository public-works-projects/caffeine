use super::{
    array, name, smt,
    sorts::{Sort, Sorts, validate_sort_name},
    symbol,
};
use caffeine_kernel::components;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

pub(super) const CONSTRUCTOR: u64 = 2048;
pub(super) const RECOGNIZER: u64 = 2049;
pub(super) const INDEXED_TESTER: u64 = 2050;
pub(super) const ACCESSOR: u64 = 2051;

type Field<'a> = (&'a str, Sort<'a>);
type Constructor<'a> = (&'a str, Vec<Field<'a>>);

pub(super) struct Datatype<'a> {
    name: &'a str,
    formals: Vec<&'a str>,
    constructors: Vec<Constructor<'a>>,
}

#[derive(Default)]
pub(super) struct Datatypes<'a> {
    entries: BTreeMap<&'a str, Datatype<'a>>,
    names: BTreeSet<&'a str>,
}

impl<'a> Datatypes<'a> {
    pub(super) fn read(catalog: &'a [Value], sorts: &mut Sorts<'a>) -> Result<Self, String> {
        let mut data = Self::default();
        for value in catalog {
            let entry = Datatype::read(value)?;
            if sorts
                .datatypes
                .insert(entry.name, entry.formals.len())
                .is_some()
            {
                return Err(format!("duplicate snapshot datatype '{}'", entry.name));
            }
            data.names
                .extend(entry.constructors.iter().flat_map(|(ctor, fields)| {
                    std::iter::once(*ctor).chain(fields.iter().map(|(field, _)| *field))
                }));
            data.entries.insert(entry.name, entry);
        }
        for entry in data.entries.values() {
            for (_, fields) in &entry.constructors {
                for (_, ty) in fields {
                    sorts.record(ty, Some(&entry.formals))?;
                }
            }
        }
        Ok(data)
    }

    pub(super) fn contains_name(&self, name: &str) -> bool {
        self.names.contains(name)
    }

    pub(super) fn application(
        &self,
        kind: u64,
        name: &str,
        inputs: &[Sort<'a>],
        result: &Sort<'a>,
    ) -> Result<String, String> {
        let target = match (kind, inputs) {
            (CONSTRUCTOR, _) => result,
            (RECOGNIZER | INDEXED_TESTER | ACCESSOR, [arg]) => arg,
            _ => return Err(format!("malformed datatype application '{name}'")),
        };
        let Sort::Data(datatype, args) = target else {
            return Err(format!("expected datatype rank for '{name}'"));
        };
        let entry = self
            .entries
            .get(datatype)
            .ok_or("missing typed snapshot datatype")?;
        let mut substitutions = entry
            .formals
            .iter()
            .copied()
            .zip(args.iter().cloned())
            .collect();
        let constructor = entry.constructors.iter().find(|(ctor, _)| *ctor == name);
        let valid = match kind {
            CONSTRUCTOR => constructor.is_some_and(|(_, fields)| {
                fields.len() == inputs.len()
                    && fields
                        .iter()
                        .zip(inputs)
                        .all(|((_, ty), actual)| ty.matches(actual, &mut substitutions))
            }),
            RECOGNIZER | INDEXED_TESTER => {
                constructor.is_some() && *result == Sort::Builtin("Bool")
            }
            ACCESSOR => entry
                .constructors
                .iter()
                .flat_map(|(_, fields)| fields)
                .find(|(field, _)| *field == name)
                .is_some_and(|(_, ty)| ty.matches(result, &mut substitutions)),
            _ => false,
        };
        if !valid {
            return Err(format!("inconsistent datatype rank for '{name}'"));
        }
        let name = symbol(name)?;
        match kind {
            RECOGNIZER | INDEXED_TESTER => Ok(format!("(_ is {name})")),
            CONSTRUCTOR | ACCESSOR => Ok(format!("(as {name} {})", result.smt()?)),
            _ => unreachable!("only admitted datatype applications"),
        }
    }

    pub(super) fn emit(&self, sorts: &Sorts<'_>, output: &mut String) -> Result<(), String> {
        let entries: Vec<_> = self.entries.values().collect();
        let indices: BTreeMap<_, _> = entries
            .iter()
            .enumerate()
            .map(|(i, d)| (d.name, i))
            .collect();
        let edges: Vec<_> = entries
            .iter()
            .map(|entry| entry.dependencies(&indices))
            .collect();
        // Z3 treats each command as one potentially mutual family. An
        // external parametric datatype must already be committed before a
        // new datatype can embed it at its own sort, as in List(Tree).
        for group in components(&edges) {
            emit_group(group.into_iter().map(|i| entries[i]), sorts, output)?;
        }
        Ok(())
    }
}

fn emit_group<'a>(
    entries: impl Iterator<Item = &'a Datatype<'a>>,
    sorts: &Sorts<'_>,
    output: &mut String,
) -> Result<(), String> {
    let mut heads = Vec::new();
    let mut bodies = Vec::new();
    for entry in entries {
        heads.push(format!("({} {})", symbol(entry.name)?, entry.formals.len()));
        bodies.push(entry.body(sorts)?);
    }
    smt::line(
        output,
        format!(
            "(declare-datatypes ({}) ({}))",
            heads.join(" "),
            bodies.join(" ")
        ),
    )
}

impl<'a> Datatype<'a> {
    fn read(value: &'a Value) -> Result<Self, String> {
        let (label, constructors, formals) = match array(value)? {
            [label, constructors, formals] => (label, constructors, array(formals)?),
            [label, constructors] => (label, constructors, &[][..]),
            _ => return Err("malformed typed snapshot datatype entry".into()),
        };
        let name = name(label)?;
        validate_sort_name(name)?;
        let mut formal_names = BTreeSet::new();
        let formals = formals
            .iter()
            .map(super::name)
            .collect::<Result<Vec<_>, _>>()?;
        for &formal in &formals {
            validate_sort_name(formal)?;
            if !formal_names.insert(formal) {
                return Err(format!("duplicate datatype formal '{formal}'"));
            }
        }
        let mut names = BTreeSet::new();
        let constructors = array(constructors)?
            .iter()
            .map(|value| Self::constructor(value, &mut names))
            .collect::<Result<Vec<_>, _>>()?;
        if constructors.is_empty() {
            return Err(format!("snapshot datatype '{name}' has no constructors"));
        }
        Ok(Self {
            name,
            formals,
            constructors,
        })
    }

    fn constructor(
        value: &'a Value,
        names: &mut BTreeSet<&'a str>,
    ) -> Result<Constructor<'a>, String> {
        let [ctor, fields] = array(value)? else {
            return Err("malformed snapshot constructor".into());
        };
        let ctor = unique_symbol(ctor, names)?;
        let fields = array(fields)?
            .iter()
            .map(|value| {
                let [field, sort] = array(value)? else {
                    return Err("malformed snapshot selector".into());
                };
                Ok((unique_symbol(field, names)?, Sort::read(sort, 0)?))
            })
            .collect::<Result<_, String>>()?;
        Ok((ctor, fields))
    }

    fn formal_aliases(&self, sorts: &Sorts<'_>) -> BTreeMap<&'a str, String> {
        let mut candidates = (0..).map(|i| format!("$caffeine.snapshot.formal.{i}"));
        let mut aliases = BTreeMap::new();
        for &formal in &self.formals {
            if sorts.contains_name(formal) {
                let alias = candidates
                    .find(|name| {
                        !sorts.contains_name(name) && !self.formals.contains(&name.as_str())
                    })
                    .expect("a finite sort catalog leaves fresh names");
                aliases.insert(formal, alias);
            }
        }
        aliases
    }

    fn body(&self, sorts: &Sorts<'_>) -> Result<String, String> {
        // Captures distinguish formal occurrences from native sort heads even
        // when their spellings coincide. SMT-LIB needs distinct spellings.
        let aliases = self.formal_aliases(sorts);
        let formal = |name: &str| symbol(aliases.get(name).map_or(name, String::as_str));
        let mut constructors = Vec::new();
        for (name, fields) in &self.constructors {
            let mut text = format!("({}", symbol(name)?);
            for (selector, ty) in fields {
                write!(text, " ({} {})", symbol(selector)?, ty.smt_with(&formal)?).unwrap();
            }
            text.push(')');
            constructors.push(text);
        }
        let body = format!("({})", constructors.join(" "));
        if self.formals.is_empty() {
            return Ok(body);
        }
        let formals = self
            .formals
            .iter()
            .copied()
            .map(formal)
            .collect::<Result<Vec<_>, _>>()?;
        Ok(format!("(par ({}) {body})", formals.join(" ")))
    }

    fn dependencies(&self, indices: &BTreeMap<&str, usize>) -> Vec<usize> {
        let mut edges = Vec::new();
        for (_, fields) in &self.constructors {
            for (_, sort) in fields {
                collect_dependencies(sort, indices, &mut edges);
            }
        }
        edges.sort_unstable();
        edges.dedup();
        edges
    }
}

fn collect_dependencies(sort: &Sort<'_>, indices: &BTreeMap<&str, usize>, edges: &mut Vec<usize>) {
    let arguments = match sort {
        Sort::Data(head, args) => {
            // Catalogue validation has already resolved this head and arity.
            edges.push(indices[head]);
            args
        }
        Sort::Opaque(_, args) => args,
        _ => return,
    };
    for arg in arguments {
        collect_dependencies(arg, indices, edges);
    }
}

fn unique_symbol<'a>(value: &'a Value, names: &mut BTreeSet<&'a str>) -> Result<&'a str, String> {
    let name = name(value)?;
    super::catalog::function_name(name)?;
    if !names.insert(name) {
        return Err(format!("duplicate datatype symbol '{name}'"));
    }
    Ok(name)
}
