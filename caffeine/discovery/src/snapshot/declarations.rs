use super::{
    datatypes::{self, Datatype},
    name, word,
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(PartialEq, Eq)]
pub(super) enum Role {
    Plain,
    Constructor,
    Accessor,
    Tester(String),
}

#[derive(PartialEq, Eq)]
pub(super) struct Rank {
    pub(super) inputs: Vec<String>,
    pub(super) output: String,
    role: Role,
}

#[derive(PartialEq, Eq)]
pub(super) struct Signature {
    pub(super) sorts: BTreeSet<String>,
    pub(super) ranks: BTreeMap<String, Rank>,
    datatypes: BTreeMap<String, Datatype>,
}

impl Default for Signature {
    fn default() -> Self {
        Self {
            sorts: ["Bool".into(), "Int".into(), "Real".into()].into(),
            ranks: BTreeMap::new(),
            datatypes: BTreeMap::new(),
        }
    }
}

impl Signature {
    pub(super) fn read(text: &str) -> Result<Self, String> {
        let mut signature = Self::default();
        let mut types = Vec::new();
        let mut ranks = Vec::new();
        for line in text.lines() {
            let line = line.split("//").next().unwrap_or("").trim();
            match line.split_once(char::is_whitespace) {
                Some(("data", rest)) => types.push(Datatype::parse(rest)?),
                Some(("sort", _)) => signature.declaration(line)?,
                _ if !line.is_empty() => ranks.push(line),
                _ => (),
            }
        }
        signature.register_datatypes(types)?;
        for line in ranks {
            signature.declaration(line)?;
        }
        signature.install_datatype_ranks()?;
        Ok(signature)
    }

    pub(super) fn register_datatypes(&mut self, types: Vec<Datatype>) -> Result<(), String> {
        for datatype in types {
            let name = datatype.name.clone();
            if datatype.constructors.is_empty() || !self.sorts.insert(name.clone()) {
                return Err(format!("invalid or duplicate snapshot datatype '{name}'"));
            }
            self.datatypes.insert(name, datatype);
        }
        Ok(())
    }

    pub(super) fn install_datatype_ranks(&mut self) -> Result<(), String> {
        // Move the catalog out while deriving ranks to keep it independent of
        // mutable rank insertion. Any invalid declaration rejects the snapshot.
        let types = std::mem::take(&mut self.datatypes);
        let result = types.values().try_for_each(|dt| self.install(dt));
        self.datatypes = types;
        result
    }

    fn install(&mut self, datatype: &Datatype) -> Result<(), String> {
        let ty = &datatype.name;
        let domain = [ty.clone()];
        for ctor in &datatype.constructors {
            let inputs = ctor.fields.iter().map(|field| field.sort.clone()).collect();
            self.install_rank(&ctor.name, inputs, ty, Role::Constructor)?;
            for field in &ctor.fields {
                self.install_rank(&field.name, domain.to_vec(), &field.sort, Role::Accessor)?;
            }
            self.install_rank(
                &datatypes::tester(&ctor.name),
                domain.to_vec(),
                "Bool",
                Role::Tester(ctor.name.clone()),
            )?;
        }
        Ok(())
    }

    fn install_rank(
        &mut self,
        name: &str,
        inputs: Vec<String>,
        output: &str,
        role: Role,
    ) -> Result<(), String> {
        if !self.ranks.contains_key(name) {
            self.insert(name, inputs.clone(), output)?;
        } else if role == Role::Constructor {
            return Err(format!("duplicate snapshot constructor '{name}'"));
        }
        let rank = self
            .ranks
            .get_mut(name)
            .ok_or("missing installed datatype rank")?;
        if rank.role != Role::Plain || rank.inputs != inputs || rank.output != output {
            return Err(format!(
                "inconsistent snapshot datatype signature for '{name}'"
            ));
        }
        rank.role = role;
        Ok(())
    }

    fn declaration(&mut self, line: &str) -> Result<(), String> {
        let invalid = || format!("invalid snapshot declaration '{line}'");
        let (kind, rest) = line.split_once(char::is_whitespace).ok_or_else(invalid)?;
        let rest = rest.trim();
        match kind {
            "sort" if name(rest) => {
                if self.ranks.contains_key(rest) || !self.sorts.insert(rest.into()) {
                    return Err(format!("duplicate snapshot declaration '{rest}'"));
                }
                Ok(())
            }
            "constant" => {
                let (symbol, sort) = rest.split_once(':').ok_or_else(invalid)?;
                self.insert(symbol.trim(), Vec::new(), sort.trim())
            }
            "function" | "predicate" => {
                let (symbol, args) = rest.split_once('(').ok_or_else(invalid)?;
                let (args, tail) = args.split_once(')').ok_or_else(invalid)?;
                let args = args.trim();
                let inputs = if args.is_empty() {
                    Vec::new()
                } else {
                    args.split(',').map(|part| part.trim().to_owned()).collect()
                };
                let output = if kind == "predicate" && tail.trim().is_empty() {
                    "Bool"
                } else if kind == "function" {
                    tail.trim().strip_prefix("->").ok_or_else(invalid)?.trim()
                } else {
                    return Err(invalid());
                };
                self.insert(symbol.trim(), inputs, output)
            }
            _ => Err(invalid()),
        }
    }

    fn insert(&mut self, symbol: &str, inputs: Vec<String>, output: &str) -> Result<(), String> {
        if !name(symbol) || self.ranks.contains_key(symbol) || self.sorts.contains(symbol) {
            return Err(format!("invalid or duplicate snapshot symbol '{symbol}'"));
        }
        for sort in inputs.iter().map(String::as_str).chain([output]) {
            self.check_sort(sort)?;
        }
        self.ranks.insert(
            symbol.into(),
            Rank {
                inputs,
                output: output.into(),
                role: Role::Plain,
            },
        );
        Ok(())
    }

    pub(super) fn record_sort(&mut self, symbol: String) -> Result<String, String> {
        if self.ranks.contains_key(&symbol) {
            return Err(format!(
                "snapshot sort and function share the name '{symbol}'"
            ));
        }
        self.sorts.insert(symbol.clone());
        Ok(symbol)
    }

    pub(super) fn check_sort(&self, sort: &str) -> Result<(), String> {
        if self.sorts.contains(sort) || word::source_sort(sort).is_some() {
            Ok(())
        } else {
            Err(format!("undeclared snapshot sort '{sort}'"))
        }
    }

    pub(super) fn record_type_reference(
        &mut self,
        sort: String,
        datatype: bool,
    ) -> Result<String, String> {
        if datatype != self.datatypes.contains_key(&sort) {
            return Err(format!(
                "snapshot sort '{sort}' disagrees with its datatype declaration"
            ));
        }
        if word::source_sort(&sort).is_some() {
            Ok(sort)
        } else {
            self.record_sort(sort)
        }
    }

    pub(super) fn names(&self) -> BTreeSet<String> {
        self.sorts
            .iter()
            .chain(self.ranks.keys())
            .cloned()
            .collect()
    }

    pub(super) fn record_application(
        &mut self,
        symbol: &str,
        inputs: &[String],
        output: &str,
    ) -> Result<(), String> {
        if let Some(rank) = self.ranks.get(symbol) {
            return if rank.role == Role::Plain && rank.inputs == inputs && rank.output == output {
                Ok(())
            } else {
                Err(format!("inconsistent snapshot rank for '{symbol}'"))
            };
        }
        self.insert(symbol, inputs.to_vec(), output)
    }

    pub(super) fn functions(&self) -> impl Iterator<Item = (&str, &Rank)> {
        self.ranks
            .iter()
            .filter(|(_, rank)| rank.role == Role::Plain)
            .map(|(symbol, rank)| (symbol.as_str(), rank))
    }

    pub(super) fn check_datatype_application(
        &self,
        name: &str,
        inputs: &[String],
        output: &str,
        role: &Role,
    ) -> Result<(), String> {
        if self
            .ranks
            .get(name)
            .is_some_and(|r| &r.role == role && r.inputs == inputs && r.output == output)
        {
            Ok(())
        } else {
            Err(format!("invalid snapshot datatype application '{name}'"))
        }
    }

    pub(super) fn tester(&self, name: &str) -> Option<&str> {
        match &self.ranks.get(name)?.role {
            Role::Tester(ctor) => Some(ctor),
            _ => None,
        }
    }

    pub(super) fn emit_datatypes(&self, output: &mut String) -> Result<(), String> {
        datatypes::write_smt(&self.datatypes, output)
    }

    pub(super) fn opaque_sorts(&self) -> impl Iterator<Item = &str> {
        self.sorts
            .iter()
            .map(String::as_str)
            .filter(|s| !matches!(*s, "Bool" | "Int" | "Real") && !self.datatypes.contains_key(*s))
    }

    pub(super) fn source(&self) -> String {
        use std::fmt::Write;
        let mut text = String::new();
        for sort in self.opaque_sorts() {
            writeln!(text, "sort {sort}").unwrap();
        }
        for datatype in datatypes::source_order(&self.datatypes) {
            writeln!(text, "{}", datatype.source()).unwrap();
        }
        for (symbol, rank) in self
            .ranks
            .iter()
            .filter(|(_, rank)| rank.role != Role::Constructor)
        {
            if rank.inputs.is_empty() {
                writeln!(text, "constant {symbol}: {}", rank.output).unwrap();
            } else if rank.output == "Bool" {
                writeln!(text, "predicate {symbol}({})", rank.inputs.join(", ")).unwrap();
            } else {
                writeln!(
                    text,
                    "function {symbol}({}) -> {}",
                    rank.inputs.join(", "),
                    rank.output
                )
                .unwrap();
            }
        }
        text
    }
}

pub(super) fn integer(symbol: &str) -> bool {
    let digits = symbol.strip_prefix('-').unwrap_or(symbol);
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

pub(super) fn logical_rank(symbol: &str, inputs: &[String], output: &str) -> Result<bool, String> {
    let boolean =
        |arity| output == "Bool" && inputs.len() == arity && inputs.iter().all(|s| s == "Bool");
    let numeric = inputs
        .first()
        .filter(|s| matches!(s.as_str(), "Int" | "Real"));
    let homogeneous = numeric.is_some_and(|s| inputs.iter().all(|other| other == s));
    let valid = match (symbol, inputs) {
        ("true" | "false", _) => boolean(0),
        ("not", _) => boolean(1),
        ("=>", _) => boolean(2),
        ("or" | "and", _) => inputs.len() >= 2 && boolean(inputs.len()),
        ("=", [a, b]) => output == "Bool" && a == b,
        ("ite", [g, a, b]) => g == "Bool" && a == b && a == output,
        ("=" | "ite", _) => false,
        ("+" | "*", _) => inputs.len() >= 2 && homogeneous && numeric.is_some_and(|s| s == output),
        ("div" | "mod", _) => inputs == ["Int", "Int"] && output == "Int",
        ("<" | "<=" | ">" | ">=", _) => inputs.len() == 2 && homogeneous && output == "Bool",
        (n, _) if integer(n) => output == "Int" && inputs.is_empty(),
        _ => return Ok(false),
    };
    if valid {
        Ok(true)
    } else {
        Err(format!("invalid built-in snapshot rank for '{symbol}'"))
    }
}
