use super::name;
use std::collections::{BTreeMap, BTreeSet};

#[derive(PartialEq, Eq)]
pub(super) struct Rank {
    pub(super) inputs: Vec<String>,
    pub(super) output: String,
}

#[derive(PartialEq, Eq)]
pub(super) struct Signature {
    pub(super) sorts: BTreeSet<String>,
    pub(super) ranks: BTreeMap<String, Rank>,
}

impl Default for Signature {
    fn default() -> Self {
        Self {
            sorts: ["Bool".into(), "Int".into()].into(),
            ranks: BTreeMap::new(),
        }
    }
}

impl Signature {
    pub(super) fn read(text: &str) -> Result<Self, String> {
        let mut signature = Self::default();
        for line in text.lines() {
            let line = line.split("//").next().unwrap_or("").trim();
            if !line.is_empty() {
                signature.declaration(line)?;
            }
        }
        Ok(signature)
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
        if self.sorts.contains(sort) {
            Ok(())
        } else {
            Err(format!("undeclared snapshot sort '{sort}'"))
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
            return if rank.inputs == inputs && rank.output == output {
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
            .map(|(symbol, rank)| (symbol.as_str(), rank))
    }

    pub(super) fn opaque_sorts(&self) -> impl Iterator<Item = &str> {
        self.sorts
            .iter()
            .map(String::as_str)
            .filter(|s| !matches!(*s, "Bool" | "Int"))
    }

    pub(super) fn source(&self) -> String {
        use std::fmt::Write;
        let mut text = String::new();
        for sort in self.opaque_sorts() {
            writeln!(text, "sort {sort}").unwrap();
        }
        for (symbol, rank) in self.functions() {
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
    let arithmetic = |result| output == result && inputs.iter().all(|s| s == "Int");
    let valid = match (symbol, inputs) {
        ("true" | "false", _) => boolean(0),
        ("not", _) => boolean(1),
        ("=>", _) => boolean(2),
        ("or" | "and", _) => inputs.len() >= 2 && boolean(inputs.len()),
        ("=", [a, b]) => output == "Bool" && a == b,
        ("ite", [g, a, b]) => g == "Bool" && a == b && a == output,
        ("=" | "ite", _) => false,
        ("+" | "*", _) => inputs.len() >= 2 && arithmetic("Int"),
        ("<" | "<=" | ">" | ">=", _) => inputs.len() == 2 && arithmetic("Bool"),
        (n, _) if integer(n) => output == "Int" && inputs.is_empty(),
        _ => return Ok(false),
    };
    if valid {
        Ok(true)
    } else {
        Err(format!("invalid built-in snapshot rank for '{symbol}'"))
    }
}
