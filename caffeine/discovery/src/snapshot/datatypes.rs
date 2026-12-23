//! Monomorphic datatype signatures taken from Z3's captured declarations.
use super::{name, original_symbol, original_term_symbol, smt, source_symbol, term_symbol, word};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

pub(super) const TESTER_PREFIX: &str = "__z3_test_";

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Datatype {
    pub name: String,
    pub constructors: Vec<Constructor>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Constructor {
    pub name: String,
    pub fields: Vec<Field>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Field {
    pub name: String,
    pub sort: String,
}

pub(super) fn tester(constructor: &str) -> String {
    let mut name = TESTER_PREFIX.to_owned();
    for byte in constructor.bytes() {
        write!(name, "{byte:02x}").unwrap();
    }
    name
}

type TypeReference = (String, bool);

pub(super) fn sort_reference(value: &Value) -> Result<TypeReference, String> {
    if let Some(width) = word::captured_sort(value)? {
        return Ok((width.source_sort(), false));
    }
    if let Some(sort) = value.as_str() {
        let sort = if matches!(sort, "Bool" | "Int" | "Real") {
            sort.into()
        } else {
            source_symbol(sort)
        };
        return Ok((sort, false));
    }
    let object = value.as_object().filter(|o| o.len() == 1);
    let sort = object
        .and_then(|o| o.get("datatype"))
        .and_then(Value::as_str)
        .ok_or("invalid snapshot sort reference")?;
    if matches!(sort, "Bool" | "Int" | "Real") {
        return Err("snapshot datatype uses a built-in sort name".into());
    }
    Ok((source_symbol(sort), true))
}

pub(super) fn decode(value: &Value) -> Result<(Vec<Datatype>, Vec<TypeReference>), String> {
    let catalog = value
        .as_object()
        .filter(|o| o.len() == 1)
        .and_then(|o| o.get("datatypes"))
        .ok_or("invalid snapshot datatype metadata")?;
    let mut references = Vec::new();
    let types = array(catalog)?
        .iter()
        .map(|row| {
            let [name, constructors] = array(row)? else {
                return Err("invalid snapshot datatype entry".into());
            };
            if matches!(name.as_str(), Some("Bool" | "Int" | "Real")) {
                return Err("snapshot datatype uses a built-in sort name".into());
            }
            let name = captured_name(name, source_symbol)?;
            let constructors = array(constructors)?
                .iter()
                .map(|c| constructor(c, &mut references))
                .collect::<Result<_, _>>()?;
            Ok(Datatype { name, constructors })
        })
        .collect::<Result<Vec<_>, String>>()?;
    if types.is_empty() {
        return Err("empty snapshot datatype metadata".into());
    }
    Ok((types, references))
}

fn constructor(value: &Value, references: &mut Vec<TypeReference>) -> Result<Constructor, String> {
    let [name, fields] = array(value)? else {
        return Err("invalid snapshot constructor entry".into());
    };
    let name = captured_name(name, term_symbol)?;
    let fields = array(fields)?
        .iter()
        .map(|row| {
            let [name, sort] = array(row)? else {
                return Err("invalid snapshot selector entry".into());
            };
            let name = captured_name(name, term_symbol)?;
            let class = sort_reference(sort)?;
            let sort = class.0.clone();
            references.push(class);
            Ok(Field { name, sort })
        })
        .collect::<Result<_, String>>()?;
    Ok(Constructor { name, fields })
}

fn array(value: &Value) -> Result<&[Value], String> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| "expected a snapshot datatype array".into())
}

fn captured_name(value: &Value, display: fn(&str) -> String) -> Result<String, String> {
    value
        .as_str()
        .map(display)
        .ok_or_else(|| "expected a snapshot datatype name".into())
}

impl Datatype {
    pub(super) fn parse(text: &str) -> Result<Self, String> {
        let (sort, cases) = text
            .split_once('=')
            .ok_or("expected `=` in snapshot datatype")?;
        let sort = read_name(sort.trim(), original_symbol)?;
        let constructors = cases
            .split('|')
            .map(|c| Constructor::parse(c.trim()))
            .collect::<Result<_, _>>()?;
        Ok(Self {
            name: sort,
            constructors,
        })
    }

    pub(super) fn source(&self) -> String {
        let cases = self
            .constructors
            .iter()
            .map(Constructor::source)
            .collect::<Vec<_>>()
            .join(" | ");
        format!("data {} = {cases}", self.name)
    }
}

impl Constructor {
    fn parse(text: &str) -> Result<Self, String> {
        let Some((ctor, fields)) = text.split_once('(') else {
            return Ok(Self {
                name: read_name(text, original_term_symbol)?,
                fields: vec![],
            });
        };
        let name = read_name(ctor.trim(), original_term_symbol)?;
        let fields = fields
            .strip_suffix(')')
            .ok_or("unclosed snapshot constructor fields")?;
        let original = original_term_symbol(&name)?;
        let fields = fields
            .split(',')
            .enumerate()
            .map(|(index, field)| {
                let (selector, sort) = if let Some((selector, sort)) = field.split_once(':') {
                    (
                        read_name(selector.trim(), original_term_symbol)?,
                        sort.trim(),
                    )
                } else {
                    (
                        term_symbol(&format!("$caffeine.field.{original}.{index}")),
                        field.trim(),
                    )
                };
                Ok(Field {
                    name: selector,
                    sort: match word::source_sort(sort) {
                        Some(width) => width.source_sort(),
                        None => read_name(sort, original_symbol)?,
                    },
                })
            })
            .collect::<Result<_, String>>()?;
        Ok(Self { name, fields })
    }

    fn source(&self) -> String {
        if self.fields.is_empty() {
            return self.name.clone();
        }
        let fields = self
            .fields
            .iter()
            .map(|field| format!("{}: {}", field.name, field.sort))
            .collect::<Vec<_>>()
            .join(", ");
        format!("{}({fields})", self.name)
    }

    fn smt(&self) -> Result<String, String> {
        let mut ctor = format!("({}", smt::term_name(&self.name)?);
        for field in &self.fields {
            let name = smt::term_name(&field.name)?;
            let sort = smt::sort_name(&field.sort)?;
            write!(ctor, " ({name} {sort})").unwrap();
        }
        ctor.push(')');
        Ok(ctor)
    }
}

fn read_name(text: &str, original: fn(&str) -> Result<String, String>) -> Result<String, String> {
    if !name(text) {
        return Err(format!("invalid snapshot datatype symbol '{text}'"));
    }
    original(text)?;
    Ok(text.into())
}

pub(super) fn write_smt(
    types: &BTreeMap<String, Datatype>,
    output: &mut String,
) -> Result<(), String> {
    if types.is_empty() {
        return Ok(());
    }
    let mut heads = Vec::new();
    let mut bodies = Vec::new();
    for datatype in types.values() {
        heads.push(format!("({} 0)", smt::sort_name(&datatype.name)?));
        let constructors = datatype
            .constructors
            .iter()
            .map(Constructor::smt)
            .collect::<Result<Vec<_>, _>>()?;
        bodies.push(format!("({})", constructors.join(" ")));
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

pub(super) fn source_order(types: &BTreeMap<String, Datatype>) -> Vec<&Datatype> {
    let mut pending = BTreeMap::new();
    let mut ready = BTreeSet::new();
    let mut users = BTreeMap::<_, Vec<_>>::new();
    for (name, datatype) in types {
        let needs: BTreeSet<_> = datatype
            .constructors
            .iter()
            .flat_map(|c| &c.fields)
            .map(|f| &f.sort)
            .filter(|sort| *sort != name && types.contains_key(*sort))
            .collect();
        if needs.is_empty() {
            ready.insert(name);
        } else {
            pending.insert(name, needs.len());
            for need in needs {
                users.entry(need).or_default().push(name);
            }
        }
    }
    let mut ordered = Vec::new();
    while let Some(sort) = ready.pop_first() {
        ordered.push(&types[sort]);
        for user in users.remove(sort).into_iter().flatten() {
            if let Some(count) = pending.get_mut(user) {
                *count -= 1;
                if *count == 0 {
                    pending.remove(user);
                    ready.insert(user);
                }
            }
        }
    }
    // Native SMT uses a single declaration block and permits mutual recursion.
    ordered.extend(pending.keys().map(|sort| &types[*sort]));
    ordered
}
