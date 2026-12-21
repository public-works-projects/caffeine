mod definitions;
mod lowering;
mod unfolding;

pub(crate) use unfolding::Unfolder;

use super::printing::{int_literal, int_operator};
use super::{BOOL, Term};
use crate::syntax::{Constructor, Decl, DeclKind, Error, Pos};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone)]
struct Signature {
    inputs: Vec<String>,
    output: String,
}

#[derive(Clone)]
enum Definition {
    Plain(Clause),
    Structural {
        argument: usize,
        clauses: BTreeMap<String, Clause>,
    },
}

#[derive(Clone)]
struct Clause {
    arguments: Vec<Pattern>,
    rhs: Term,
}

#[derive(Clone)]
enum Pattern {
    Variable(String),
    Constructor { name: String, fields: Vec<String> },
}

#[derive(Clone, Default)]
pub struct Env {
    sorts: BTreeSet<String>,
    signatures: BTreeMap<String, Signature>,
    datatypes: BTreeMap<String, Vec<Constructor>>,
    definitions: BTreeMap<String, Definition>,
}

impl Env {
    pub fn known(&self, name: &str) -> bool {
        self.is_sort(name) || self.signatures.contains_key(name) || name == "false"
    }

    pub fn is_sort(&self, name: &str) -> bool {
        name == BOOL || self.sorts.contains(name)
    }

    pub fn constructors(&self, sort: &str) -> Option<&[Constructor]> {
        self.datatypes.get(sort).map(Vec::as_slice)
    }

    pub(crate) fn signatures(&self) -> BTreeMap<String, (Vec<String>, String)> {
        self.signatures
            .iter()
            .map(|(name, sig)| (name.clone(), (sig.inputs.clone(), sig.output.clone())))
            .collect()
    }

    pub(crate) fn names(&self) -> impl Iterator<Item = &String> {
        self.signatures.keys().chain(&self.sorts)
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

    pub fn declare(&mut self, decl: &Decl) -> Result<(), Error> {
        let Decl { name, kind, pos } = decl;
        self.require_fresh(name, *pos)?;
        validate_reserved_rank(name, kind, *pos)?;
        match kind {
            DeclKind::Sort => {
                self.sorts.insert(name.clone());
            }
            DeclKind::Function(inputs, output) => {
                for sort in inputs.iter().chain([output]) {
                    self.require_sort(sort, *pos)?;
                }
                self.signatures.insert(
                    name.clone(),
                    Signature {
                        inputs: inputs.clone(),
                        output: output.clone(),
                    },
                );
            }
            DeclKind::Data(constructors) => self.declare_data(name, constructors, *pos)?,
            DeclKind::Def(params, output, equations) => {
                self.declare_def(name, params, output, equations, *pos)?;
            }
            _ => return Err(pos.error("expected a sort, function, datatype, or definition")),
        }
        Ok(())
    }

    fn declare_data(
        &mut self,
        name: &str,
        constructors: &[Constructor],
        pos: Pos,
    ) -> Result<(), Error> {
        self.validate_constructors(name, constructors, pos)?;
        self.sorts.insert(name.into());
        self.datatypes.insert(name.into(), constructors.to_vec());
        for constructor in constructors {
            self.signatures.insert(
                constructor.name.clone(),
                Signature {
                    inputs: constructor.fields.clone(),
                    output: name.into(),
                },
            );
        }
        Ok(())
    }

    fn validate_constructors(
        &self,
        name: &str,
        constructors: &[Constructor],
        pos: Pos,
    ) -> Result<(), Error> {
        let mut names = BTreeSet::new();
        let mut has_base = false;
        for constructor in constructors {
            if reserved_rank_name(&constructor.name) {
                return Err(pos.error("reserved builtin symbol cannot be a constructor"));
            }
            self.require_fresh(&constructor.name, pos)?;
            if constructor.name == name || !names.insert(&constructor.name) {
                return Err(pos.error(format!("duplicate constructor `{}`", constructor.name)));
            }
            let mut recursive = false;
            for field in &constructor.fields {
                if field == name {
                    recursive = true;
                } else {
                    self.require_sort(field, pos)?;
                }
            }
            has_base |= !recursive;
        }
        if !has_base {
            return Err(pos.error(format!(
                "datatype `{name}` needs a constructor with no recursive fields"
            )));
        }
        Ok(())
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
