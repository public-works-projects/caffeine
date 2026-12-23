use super::{DEPTH_LIMIT, append, array, name, symbol};
use crate::snapshot::word::{self, Width};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fmt::{self, Display, Formatter};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Sort<'a> {
    Named(&'a str),
    Word(Width),
    Variable(&'a str),
    Applied {
        head: &'a str,
        args: Vec<Self>,
        datatype: bool,
    },
}

impl Sort<'_> {
    pub(super) fn word(&self) -> Option<Width> {
        match self {
            Self::Word(width) => Some(*width),
            _ => None,
        }
    }

    pub(super) fn datatype(&self) -> Option<&str> {
        match self {
            Self::Applied {
                head,
                datatype: true,
                ..
            } => Some(head),
            _ => None,
        }
    }
}

impl Display for Sort<'_> {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Named(name) => out.write_str(&symbol(name)),
            Self::Word(width) => out.write_str(&width.source_sort()),
            Self::Variable(name) => write!(out, "?{}", symbol(name)),
            Self::Applied { head, args, .. } => {
                out.write_str(&symbol(head))?;
                if !args.is_empty() {
                    write!(out, "[{}]", sort_list(args))?;
                }
                Ok(())
            }
        }
    }
}

pub(super) fn sort_list(sorts: &[Sort<'_>]) -> String {
    sorts
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", ")
}

#[derive(Default)]
pub(super) struct Sorts<'a> {
    opaque: BTreeMap<&'a str, usize>,
    datatypes: BTreeMap<&'a str, usize>,
}

impl<'a> Sorts<'a> {
    pub(super) fn register_datatype(&mut self, head: &'a str, arity: usize) -> Result<(), String> {
        if matches!(head, "Bool" | "Int" | "Real") || self.datatypes.insert(head, arity).is_some() {
            return Err(format!("duplicate or reserved snapshot datatype '{head}'"));
        }
        Ok(())
    }

    pub(super) fn read(&mut self, value: &'a Value) -> Result<Sort<'a>, String> {
        self.read_at(value, 0)
    }

    fn read_at(&mut self, value: &'a Value, depth: usize) -> Result<Sort<'a>, String> {
        if depth >= DEPTH_LIMIT {
            return Err("snapshot sort nesting limit exceeded".into());
        }
        if let Some(width) = word::captured_sort(value)? {
            return Ok(Sort::Word(width));
        }
        if value.is_string() {
            let sort = name(value)?;
            if !matches!(sort, "Bool" | "Int" | "Real") {
                self.opaque(sort, 0)?;
            }
            return Ok(Sort::Named(sort));
        }
        let fields = value.as_object().ok_or("invalid snapshot sort")?;
        if let Some(var) = fields.get("var").filter(|_| fields.len() == 1) {
            return Ok(Sort::Variable(name(var)?));
        }
        let (head, datatype) = match (fields.get("sort"), fields.get("datatype")) {
            (None, Some(head))
                if fields.len() == 1 || fields.len() == 2 && fields.contains_key("args") =>
            {
                (name(head)?, true)
            }
            (Some(head), None) if fields.len() == 2 && fields.contains_key("args") => {
                (name(head)?, false)
            }
            _ => return Err("invalid snapshot sort application".into()),
        };
        let args = fields
            .get("args")
            .map(array)
            .transpose()?
            .unwrap_or_default();
        if datatype {
            if self.datatypes.get(head) != Some(&args.len()) {
                return Err(format!(
                    "unknown datatype or wrong sort argument count for '{head}'"
                ));
            }
        } else {
            if args.is_empty() || matches!(head, "Bool" | "Int" | "Real") {
                return Err(format!("invalid arguments for snapshot sort '{head}'"));
            }
            self.opaque(head, args.len())?;
        }
        let args = args
            .iter()
            .map(|arg| self.read_at(arg, depth + 1))
            .collect::<Result<_, _>>()?;
        Ok(Sort::Applied {
            head,
            args,
            datatype,
        })
    }

    fn opaque(&mut self, head: &'a str, arity: usize) -> Result<(), String> {
        if self.datatypes.contains_key(head)
            || self
                .opaque
                .insert(head, arity)
                .is_some_and(|old| old != arity)
        {
            return Err(format!(
                "conflicting snapshot sort declaration for '{head}'"
            ));
        }
        Ok(())
    }

    pub(super) fn write(&self, output: &mut String) -> Result<(), String> {
        for (head, arity) in &self.opaque {
            let head = symbol(head);
            let parameters = vec!["_"; *arity].join(", ");
            let suffix = if *arity == 0 {
                String::new()
            } else {
                format!("[{parameters}]")
            };
            append(output, &format!("sort {head}{suffix}\n"))?;
        }
        Ok(())
    }
}
