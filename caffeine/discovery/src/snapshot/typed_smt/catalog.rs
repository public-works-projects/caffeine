use super::{
    array,
    datatypes::Datatypes,
    name, smt,
    sorts::{Sort, Sorts},
    symbol,
};
use serde_json::Value;
use std::collections::BTreeMap;

#[derive(Default)]
pub(super) struct Catalog<'a> {
    pub(super) sorts: Sorts<'a>,
    pub(super) datatypes: Datatypes<'a>,
    functions: BTreeMap<&'a str, Rank<'a>>,
}

#[derive(PartialEq, Eq)]
struct Rank<'a> {
    inputs: Vec<Sort<'a>>,
    output: Sort<'a>,
}

impl<'a> Rank<'a> {
    fn matches(&self, inputs: &[Sort<'a>], output: &Sort<'a>) -> bool {
        let mut sub = BTreeMap::new();
        self.inputs.len() == inputs.len()
            && self
                .inputs
                .iter()
                .zip(inputs)
                .all(|(a, b)| a.matches(b, &mut sub))
            && self.output.matches(output, &mut sub)
    }

    fn declare(&self, head: &str, script: &mut String) -> Result<(), String> {
        let head = symbol(head)?;
        let types = self
            .inputs
            .iter()
            .map(Sort::smt)
            .collect::<Result<Vec<_>, _>>()?;
        smt::line(
            script,
            format!(
                "(declare-fun {head} ({}) {})",
                types.join(" "),
                self.output.smt()?
            ),
        )
    }
}

impl<'a> Catalog<'a> {
    pub(super) fn read(metadata: Option<&'a Value>) -> Result<Self, String> {
        let mut catalog = Self::default();
        let Some(metadata) = metadata else {
            return Ok(catalog);
        };
        let entries = metadata.as_object().ok_or("malformed snapshot metadata")?;
        if entries.is_empty()
            || entries
                .keys()
                .any(|k| !matches!(k.as_str(), "datatypes" | "schemes"))
        {
            return Err("unsupported typed snapshot metadata keys".into());
        }
        if let Some(data) = entries.get("datatypes") {
            catalog.datatypes = Datatypes::read(array(data)?, &mut catalog.sorts)?;
        }
        if let Some(schemes) = entries.get("schemes") {
            for entry in array(schemes)? {
                catalog.scheme(entry)?;
            }
        }
        Ok(catalog)
    }

    fn scheme(&mut self, value: &'a Value) -> Result<(), String> {
        let [head, inputs, output] = array(value)? else {
            return Err("malformed snapshot rank scheme".into());
        };
        let head = name(head)?;
        self.valid_function_name(head)?;
        let inputs = array(inputs)?
            .iter()
            .map(|ty| Sort::read(ty, 0))
            .collect::<Result<_, _>>()?;
        let rank = Rank {
            inputs,
            output: Sort::read(output, 0)?,
        };
        for ty in rank.inputs.iter().chain([&rank.output]) {
            self.sorts.record(ty, None)?;
        }
        if self.functions.insert(head, rank).is_some() {
            return Err(format!("duplicate schematic rank '{head}'"));
        }
        Ok(())
    }

    fn valid_function_name(&self, head: &str) -> Result<(), String> {
        function_name(head)?;
        if self.datatypes.contains_name(head) {
            return Err(format!("function '{head}' collides with a datatype symbol"));
        }
        Ok(())
    }

    pub(super) fn function(
        &mut self,
        head: &'a str,
        inputs: &[Sort<'a>],
        result: &Sort<'a>,
    ) -> Result<String, String> {
        if let Some(rank) = self.functions.get(head) {
            if !rank.matches(inputs, result) {
                return Err(format!("snapshot rank mismatch for '{head}'"));
            }
            let sym = symbol(head)?;
            return if rank.output.contains_var() {
                Ok(format!("(as {sym} {})", result.smt()?))
            } else {
                Ok(sym)
            };
        }
        if result.contains_var() || inputs.iter().any(Sort::contains_var) {
            return Err(format!("missing schematic rank for '{head}'"));
        }
        self.valid_function_name(head)?;
        self.functions.insert(
            head,
            Rank {
                inputs: inputs.to_vec(),
                output: result.clone(),
            },
        );
        symbol(head)
    }

    pub(super) fn declarations(&self) -> Result<String, String> {
        let mut script = String::new();
        self.sorts.emit_opaque(&mut script)?;
        self.datatypes.emit(&self.sorts, &mut script)?;
        self.sorts.emit_variables(&mut script)?;
        for (head, rank) in &self.functions {
            rank.declare(head, &mut script)?;
        }
        Ok(script)
    }
}

pub(super) fn function_name(head: &str) -> Result<(), String> {
    crate::snapshot::mixed::check_declared_name(head)?;
    crate::snapshot::word::check_declared_name(head)?;
    if matches!(
        head,
        "true"
            | "false"
            | "not"
            | "and"
            | "or"
            | "ite"
            | "xor"
            | "distinct"
            | "="
            | "=>"
            | "+"
            | "-"
            | "*"
            | "/"
            | "<"
            | "<="
            | ">"
            | ">="
            | "div"
            | "mod"
            | "rem"
    ) {
        return Err(format!(
            "interpreted symbol cannot be redeclared as '{head}'"
        ));
    }
    symbol(head)?;
    Ok(())
}
