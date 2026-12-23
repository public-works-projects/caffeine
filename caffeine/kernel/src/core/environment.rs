mod datatypes;
mod definitions;
mod lowering;
mod ranks;

use super::printing::{int_literal, int_operator};
use super::{BOOL, Term};
use crate::syntax::{Constructor, Decl, DeclKind, Error, Pos};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone)]
struct Signature {
    inputs: Vec<String>,
    output: String,
}

#[derive(Clone, Default)]
pub struct Env {
    sorts: BTreeSet<String>,
    signatures: BTreeMap<String, Signature>,
    rank_params: BTreeMap<String, Vec<String>>,
    datatypes: BTreeMap<String, Vec<Constructor>>,
    datatype_params: BTreeMap<String, Vec<String>>,
    rigids: Vec<String>,
}

impl Env {
    pub fn known(&self, name: &str) -> bool {
        self.is_sort(name)
            || self.signatures.contains_key(name)
            || self.datatype_params.contains_key(name)
            || crate::syntax::division::reserved(name)
            || name == "false"
    }

    pub fn is_sort(&self, name: &str) -> bool {
        self.sort_in(name, |leaf| self.rigids.iter().any(|rigid| rigid == leaf))
    }

    fn is_declared_sort(&self, name: &str) -> bool {
        name == BOOL || self.sorts.contains(name)
    }

    pub(crate) fn set_rigids(&mut self, params: &[String]) {
        self.rigids = params.to_vec();
    }

    pub(crate) fn rigids(&self) -> &[String] {
        &self.rigids
    }

    pub(crate) fn signatures(&self) -> BTreeMap<String, (Vec<String>, String)> {
        self.signatures
            .iter()
            .map(|(name, sig)| (name.clone(), (sig.inputs.clone(), sig.output.clone())))
            .collect()
    }

    pub(crate) fn names(&self) -> impl Iterator<Item = &String> {
        self.signatures
            .keys()
            .chain(&self.sorts)
            .chain(self.datatype_params.keys())
            .chain(&self.rigids)
    }

    fn require_fresh(&self, name: &str, pos: Pos) -> Result<(), Error> {
        if self.known(name) {
            Err(pos.error(format!("name `{name}` is already declared")))
        } else {
            Ok(())
        }
    }

    fn require_sort(&self, sort: &str, pos: Pos) -> Result<(), Error> {
        if !self.is_sort(sort) {
            return Err(pos.error(format!("unknown sort `{sort}`")));
        }
        Ok(())
    }

    pub fn declare(
        &mut self,
        decl: &Decl,
        fact_exists: impl Fn(&str) -> bool,
    ) -> Result<Vec<(String, Term)>, Error> {
        let Decl {
            name,
            kind,
            pos,
            sort_params,
        } = decl;
        self.require_fresh(name, *pos)?;
        validate_reserved_rank(name, kind, *pos)?;
        if !sort_params.is_empty() && !matches!(kind, DeclKind::Function(..) | DeclKind::Data(_)) {
            return Err(pos.error("sort parameters are not supported for this declaration"));
        }
        match kind {
            DeclKind::Sort => {
                self.sorts.insert(name.clone());
            }
            DeclKind::Function(inputs, output) => {
                self.declare_rank(decl, inputs, output, fact_exists)?;
            }
            DeclKind::Data(_) => self.declare_datatypes(std::slice::from_ref(decl), fact_exists)?,
            DeclKind::Def(..) => {
                let mut definitions = self.declare_defs(std::slice::from_ref(decl), fact_exists)?;
                return Ok(definitions.pop().expect("one admitted definition"));
            }
            _ => return Err(pos.error("expected a sort, function, datatype, or definition")),
        }
        Ok(Vec::new())
    }
}

fn reserved_rank_name(name: &str) -> bool {
    name == "$ite" || name.starts_with("$ite.") || name.starts_with("$int.")
}

fn validate_reserved_rank(name: &str, kind: &DeclKind, pos: Pos) -> Result<(), Error> {
    if !reserved_rank_name(name) {
        return Ok(());
    }
    let DeclKind::Function(args, result) = kind else {
        return Err(pos.error("reserved builtin symbol requires a function rank"));
    };
    let valid = if let Some(sort) = name.strip_prefix("$ite.") {
        result == sort && args.as_slice() == [BOOL, sort, sort]
    } else if int_literal(name).is_some() {
        result == "Int" && args.is_empty()
    } else if crate::syntax::division::name(name).is_some() {
        result == "Int" && args.as_slice() == ["Int", "Int"]
    } else if let Some(operator) = int_operator(name) {
        let expected = if matches!(operator, "+" | "*") {
            "Int"
        } else {
            BOOL
        };
        result == expected && args.as_slice() == ["Int", "Int"]
    } else {
        false
    };
    if valid {
        Ok(())
    } else {
        Err(pos.error("invalid rank for a reserved builtin symbol"))
    }
}
