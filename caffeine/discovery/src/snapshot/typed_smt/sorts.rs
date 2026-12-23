use super::{DEPTH, array, name, smt, symbol};
use crate::snapshot::word::{self, Width};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Sort<'a> {
    Builtin(&'a str),
    Word(Width),
    Variable(&'a str),
    Opaque(&'a str, Vec<Self>),
    Data(&'a str, Vec<Self>),
}

impl<'a> Sort<'a> {
    pub(super) fn word(&self) -> Option<Width> {
        match self {
            Self::Word(width) => Some(*width),
            _ => None,
        }
    }

    pub(super) fn read(value: &'a Value, depth: usize) -> Result<Self, String> {
        if depth == DEPTH {
            return Err("typed snapshot sort nesting limit exceeded".into());
        }
        if let Some(width) = word::captured_smt_sort(value)? {
            return Ok(Self::Word(width));
        }
        if let Some(text) = value.as_str() {
            return Ok(match text {
                "Bool" | "Int" | "Real" => Self::Builtin(text),
                _ => Self::Opaque(text, Vec::new()),
            });
        }
        let object = value.as_object().ok_or("expected a typed snapshot sort")?;
        if let Some(var) = object.get("var").filter(|_| object.len() == 1) {
            return Ok(Self::Variable(name(var)?));
        }
        let (head, datatype) = if let Some(data) = object.get("datatype") {
            (name(data)?, true)
        } else {
            (
                name(object.get("sort").ok_or("missing snapshot sort name")?)?,
                false,
            )
        };
        let args = match object.get("args") {
            Some(args) if object.len() == 2 => array(args)?
                .iter()
                .map(|arg| Self::read(arg, depth + 1))
                .collect::<Result<_, _>>()?,
            None if datatype && object.len() == 1 => Vec::new(),
            _ => return Err("malformed snapshot sort application".into()),
        };
        Ok(if datatype {
            Self::Data(head, args)
        } else {
            Self::Opaque(head, args)
        })
    }

    pub(super) fn smt(&self) -> Result<String, String> {
        self.smt_with(&symbol)
    }

    pub(super) fn smt_with(
        &self,
        formal: &impl Fn(&str) -> Result<String, String>,
    ) -> Result<String, String> {
        match self {
            Self::Builtin(name) => Ok((*name).into()),
            Self::Word(width) => Ok(width.smt_sort()),
            Self::Variable(name) => formal(name),
            Self::Opaque(name, args) | Self::Data(name, args) => {
                let head = symbol(name)?;
                if args.is_empty() {
                    return Ok(head);
                }
                let types = args
                    .iter()
                    .map(|arg| arg.smt_with(formal))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(format!("({head} {})", types.join(" ")))
            }
        }
    }

    pub(super) fn contains_var(&self) -> bool {
        match self {
            Self::Variable(_) => true,
            Self::Opaque(_, args) | Self::Data(_, args) => args.iter().any(Self::contains_var),
            Self::Builtin(_) | Self::Word(_) => false,
        }
    }

    pub(super) fn matches(
        &self,
        actual: &Self,
        substitution: &mut BTreeMap<&'a str, Self>,
    ) -> bool {
        match (self, actual) {
            (Self::Variable(v), ty) => substitution.entry(v).or_insert_with(|| ty.clone()) == ty,
            (Self::Opaque(f, a), Self::Opaque(g, b)) | (Self::Data(f, a), Self::Data(g, b)) => {
                f == g
                    && a.len() == b.len()
                    && a.iter().zip(b).all(|(x, y)| x.matches(y, substitution))
            }
            _ => self == actual,
        }
    }
}

#[derive(Default)]
pub(super) struct Sorts<'a> {
    pub(super) datatypes: BTreeMap<&'a str, usize>,
    opaque: BTreeMap<&'a str, usize>,
    variables: BTreeSet<&'a str>,
}

impl<'a> Sorts<'a> {
    pub(super) fn contains_name(&self, name: &str) -> bool {
        self.datatypes.contains_key(name)
            || self.opaque.contains_key(name)
            || self.variables.contains(name)
    }

    pub(super) fn record(
        &mut self,
        sort: &Sort<'a>,
        formals: Option<&[&str]>,
    ) -> Result<(), String> {
        let args = match sort {
            Sort::Builtin(_) | Sort::Word(_) => return Ok(()),
            Sort::Variable(v) => {
                if let Some(formals) = formals {
                    if !formals.contains(v) {
                        return Err(format!("unknown datatype sort variable '{v}'"));
                    }
                } else {
                    self.record_variable(v)?;
                }
                return Ok(());
            }
            Sort::Opaque(head, args) => {
                if self.datatypes.contains_key(head) || self.variables.contains(head) {
                    return Err(format!("conflicting sort declaration '{head}'"));
                }
                validate_sort_name(head)?;
                if *self.opaque.entry(head).or_insert(args.len()) != args.len() {
                    return Err(format!("inconsistent sort arity for '{head}'"));
                }
                args
            }
            Sort::Data(head, args) => {
                if self.datatypes.get(head) != Some(&args.len()) {
                    return Err(format!("unknown datatype or arity mismatch for '{head}'"));
                }
                args
            }
        };
        for arg in args {
            self.record(arg, formals)?;
        }
        Ok(())
    }

    fn record_variable(&mut self, name: &'a str) -> Result<(), String> {
        validate_sort_name(name)?;
        if self.opaque.contains_key(name) || self.datatypes.contains_key(name) {
            return Err(format!(
                "sort variable collides with declared sort '{name}'"
            ));
        }
        self.variables.insert(name);
        Ok(())
    }

    pub(super) fn emit_opaque(&self, output: &mut String) -> Result<(), String> {
        for (name, arity) in &self.opaque {
            smt::line(output, format!("(declare-sort {} {arity})", symbol(name)?))?;
        }
        Ok(())
    }

    pub(super) fn emit_variables(&self, output: &mut String) -> Result<(), String> {
        for name in &self.variables {
            smt::line(output, format!("(declare-type-var {})", symbol(name)?))?;
        }
        Ok(())
    }
}

pub(super) fn validate_sort_name(name: &str) -> Result<(), String> {
    if matches!(
        name,
        "Bool"
            | "Int"
            | "Real"
            | "String"
            | "Array"
            | "Seq"
            | "RegEx"
            | "BitVec"
            | "FloatingPoint"
            | "RoundingMode"
    ) {
        return Err(format!("unsupported typed snapshot sort name '{name}'"));
    }
    symbol(name)?;
    Ok(())
}
