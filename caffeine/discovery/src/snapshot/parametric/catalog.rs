use super::{
    append, array, name,
    sorts::{Sort, Sorts, sort_list},
    symbol, term_symbol,
};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

pub(super) const UNINTERPRETED: u64 = 49167;
pub(super) const STOCK_UNINTERPRETED: u64 = 45102;
pub(super) const CONSTRUCTOR: u64 = 2048;
pub(super) const RECOGNIZER: u64 = 2049;
pub(super) const TESTER: u64 = 2050;
pub(super) const ACCESSOR: u64 = 2051;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Role {
    Function,
    Constructor,
    Selector,
    Tester(u64),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Rank<'a> {
    pub(super) name: &'a str,
    pub(super) role: Role,
    pub(super) inputs: Vec<Sort<'a>>,
    pub(super) result: Sort<'a>,
}

impl Rank<'_> {
    pub(super) fn declaration(&self) -> String {
        let name = term_symbol(self.name);
        match self.role {
            Role::Function if self.inputs.is_empty() => format!("constant {name}: {}", self.result),
            Role::Function if self.result == Sort::Named("Bool") => {
                format!("predicate {name}({})", sort_list(&self.inputs))
            }
            Role::Function => format!(
                "function {name}({}) -> {}",
                sort_list(&self.inputs),
                self.result
            ),
            Role::Constructor => format!(
                "constructor {name}({}) -> {}",
                sort_list(&self.inputs),
                self.result
            ),
            Role::Selector => format!(
                "selector {name}({}) -> {}",
                sort_list(&self.inputs),
                self.result
            ),
            Role::Tester(_) => format!(
                "tester {name}({}) -> {}",
                sort_list(&self.inputs),
                self.result
            ),
        }
    }

    pub(super) fn application(&self, args: &[String]) -> String {
        let name = term_symbol(self.name);
        if self.inputs.is_empty() {
            return format!("({name}: {})", self.result);
        }
        let name = if matches!(self.role, Role::Tester(_)) {
            format!("is {name}")
        } else {
            name
        };
        format!(
            "{name}[({}) -> {}]({})",
            sort_list(&self.inputs),
            self.result,
            args.join(", ")
        )
    }
}

struct Datatype<'a> {
    params: Vec<&'a str>,
    constructors: Vec<Constructor<'a>>,
}

struct Constructor<'a> {
    name: &'a str,
    fields: Vec<(&'a str, Sort<'a>)>,
}

#[derive(Default)]
pub(super) struct Catalog<'a> {
    datatypes: BTreeMap<&'a str, Datatype<'a>>,
    schemes: BTreeSet<Rank<'a>>,
}

impl<'a> Catalog<'a> {
    pub(super) fn read(header: Option<&'a Value>, sorts: &mut Sorts<'a>) -> Result<Self, String> {
        let mut catalog = Self::default();
        let Some(header) = header else {
            return Ok(catalog);
        };
        let fields = header
            .as_object()
            .filter(|m| {
                !m.is_empty()
                    && m.keys()
                        .all(|k| matches!(k.as_str(), "datatypes" | "schemes"))
            })
            .ok_or("invalid parametric snapshot metadata")?;
        let datatypes = fields
            .get("datatypes")
            .map(array)
            .transpose()?
            .unwrap_or_default();
        let parsed = datatypes
            .iter()
            .map(parse_header)
            .collect::<Result<Vec<_>, _>>()?;
        for entry in &parsed {
            sorts.register_datatype(entry.name, entry.params.len())?;
        }
        for entry in parsed {
            catalog.datatypes.insert(entry.name, entry.datatype(sorts)?);
        }
        if let Some(schemes) = fields.get("schemes") {
            for row in array(schemes)? {
                let [symbol, inputs, result] = array(row)? else {
                    return Err("invalid snapshot scheme".into());
                };
                let symbol = name(symbol)?;
                crate::snapshot::mixed::check_declared_name(symbol)?;
                crate::snapshot::word::check_declared_name(symbol)?;
                catalog.schemes.insert(Rank {
                    name: symbol,
                    role: Role::Function,
                    inputs: array(inputs)?
                        .iter()
                        .map(|sort| sorts.read(sort))
                        .collect::<Result<_, _>>()?,
                    result: sorts.read(result)?,
                });
            }
        }
        Ok(catalog)
    }

    pub(super) fn datatype_role(&self, rank: &Rank<'_>) -> Result<(), String> {
        let datatype = match rank.role {
            Role::Constructor => rank.result.datatype(),
            Role::Selector | Role::Tester(_) if rank.inputs.len() == 1 => rank.inputs[0].datatype(),
            _ => None,
        };
        let datatype = datatype
            .and_then(|name| self.datatypes.get(name))
            .ok_or_else(|| format!("missing datatype for captured rank '{}'", rank.name))?;
        // Check the role and shape only. The concrete rank comes from the capture.
        let valid = match rank.role {
            Role::Constructor => datatype
                .constructors
                .iter()
                .any(|ctor| ctor.name == rank.name && ctor.fields.len() == rank.inputs.len()),
            Role::Selector => datatype
                .constructors
                .iter()
                .any(|ctor| ctor.fields.iter().any(|(field, _)| *field == rank.name)),
            Role::Tester(_) => {
                rank.result == Sort::Named("Bool")
                    && datatype
                        .constructors
                        .iter()
                        .any(|ctor| ctor.name == rank.name)
            }
            Role::Function => false,
        };
        if !valid {
            return Err(format!("invalid captured datatype rank '{}'", rank.name));
        }
        Ok(())
    }

    pub(super) fn write(&self, out: &mut String) -> Result<(), String> {
        for (head, datatype) in &self.datatypes {
            let params = datatype
                .params
                .iter()
                .map(|p| format!("?{}", symbol(p)))
                .collect::<Vec<_>>()
                .join(", ");
            let suffix = if datatype.params.is_empty() {
                String::new()
            } else {
                format!("[{params}]")
            };
            let cases = datatype
                .constructors
                .iter()
                .map(Constructor::display)
                .collect::<Vec<_>>()
                .join(" | ");
            append(out, &format!("data {}{suffix} = {cases}\n", symbol(head)))?;
        }
        for scheme in &self.schemes {
            append(out, &format!("scheme {}\n", scheme.declaration()))?;
        }
        Ok(())
    }
}

struct Header<'a> {
    name: &'a str,
    constructors: &'a [Value],
    params: Vec<&'a str>,
}

fn parse_header(value: &Value) -> Result<Header<'_>, String> {
    let (head, constructors, params) = match array(value)? {
        [head, constructors] => (head, constructors, vec![]),
        [head, constructors, params] => (
            head,
            constructors,
            array(params)?
                .iter()
                .map(name)
                .collect::<Result<Vec<_>, _>>()?,
        ),
        _ => return Err("invalid snapshot datatype entry".into()),
    };
    if params.iter().copied().collect::<BTreeSet<_>>().len() != params.len() {
        return Err("duplicate snapshot datatype parameter".into());
    }
    Ok(Header {
        name: name(head)?,
        constructors: array(constructors)?,
        params,
    })
}

impl<'a> Header<'a> {
    fn datatype(self, sorts: &mut Sorts<'a>) -> Result<Datatype<'a>, String> {
        let constructors = self
            .constructors
            .iter()
            .map(|row| Constructor::read(row, sorts))
            .collect::<Result<Vec<_>, _>>()?;
        let names: BTreeSet<_> = constructors.iter().map(|c| c.name).collect();
        if constructors.is_empty() || names.len() != constructors.len() {
            return Err(format!(
                "invalid constructor list for snapshot datatype '{}'",
                self.name
            ));
        }
        for (_, sort) in constructors.iter().flat_map(|c| c.fields.iter()) {
            require_parameters(sort, &self.params)?;
        }
        Ok(Datatype {
            params: self.params,
            constructors,
        })
    }
}

fn require_parameters(sort: &Sort<'_>, parameters: &[&str]) -> Result<(), String> {
    match sort {
        Sort::Variable(var) if !parameters.contains(var) => {
            Err(format!("unbound snapshot datatype parameter '{var}'"))
        }
        Sort::Applied { args, .. } => args
            .iter()
            .try_for_each(|arg| require_parameters(arg, parameters)),
        _ => Ok(()),
    }
}

impl<'a> Constructor<'a> {
    fn read(value: &'a Value, sorts: &mut Sorts<'a>) -> Result<Self, String> {
        let [head, fields] = array(value)? else {
            return Err("invalid snapshot constructor entry".into());
        };
        let mut names = BTreeSet::new();
        let mut result = Vec::new();
        for field in array(fields)? {
            let [head, sort] = array(field)? else {
                return Err("invalid snapshot selector entry".into());
            };
            let field = name(head)?;
            if !names.insert(field) {
                return Err(format!(
                    "duplicate selector '{field}' in snapshot constructor"
                ));
            }
            result.push((field, sorts.read(sort)?));
        }
        Ok(Self {
            name: name(head)?,
            fields: result,
        })
    }

    fn display(&self) -> String {
        let name = term_symbol(self.name);
        if self.fields.is_empty() {
            return name;
        }
        let fields = self
            .fields
            .iter()
            .map(|(field, sort)| format!("{}: {sort}", term_symbol(field)))
            .collect::<Vec<_>>()
            .join(", ");
        format!("{name}({fields})")
    }
}
