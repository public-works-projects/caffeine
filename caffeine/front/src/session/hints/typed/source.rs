use super::shape::{Application, binder, ground_name};
use super::{Document, MAX_DEPTH, Obligation, Quantifier, Substitution, Value};
use crate::session::encode::source_term;
use crate::session::hints::{BTreeMap, BTreeSet, terms::leading_sorts};
use caffeine_kernel::syntax::{Applied, DeclKind, Expr};

pub(super) struct Scope<'a> {
    doc: &'a Document,
    goal: &'a Obligation,
    named: BTreeMap<&'a str, bool>,
    rigids: BTreeMap<&'a str, &'a str>,
    generic_functions: BTreeSet<&'a str>,
}

impl<'a> Scope<'a> {
    pub fn new(
        doc: &'a Document,
        goal: &'a Obligation,
        rigids: &'a BTreeMap<String, String>,
    ) -> Self {
        let mut named = BTreeMap::from([("Int", false), ("Bool", false)]);
        let mut generic_functions = BTreeSet::new();
        for decl in doc
            .decls
            .iter()
            .take_while(|decl| decl.name != goal.theorem)
        {
            if decl.sort_params.is_empty()
                && matches!(decl.kind, DeclKind::Sort | DeclKind::Data(_))
            {
                named.insert(decl.name.as_str(), matches!(decl.kind, DeclKind::Data(_)));
            }
            if !decl.sort_params.is_empty() && matches!(decl.kind, DeclKind::Function(..)) {
                generic_functions.insert(decl.name.as_str());
            }
        }
        Self {
            doc,
            goal,
            named,
            rigids: rigids
                .iter()
                .map(|(source, native)| (native.as_str(), source.as_str()))
                .collect(),
            generic_functions,
        }
    }

    fn sort(&self, native: &Value) -> Option<&str> {
        let (name, datatype) = ground_name(native)?;
        if !datatype && let Some(source) = self.rigids.get(name) {
            return Some(source);
        }
        let (&source, &is_datatype) = self.named.get_key_value(name)?;
        (datatype == is_datatype).then_some(source)
    }

    pub fn actuals(
        &self,
        formals: &[String],
        substitution: &Substitution<'_>,
    ) -> Option<Vec<String>> {
        formals
            .iter()
            .map(|formal| Some(self.sort(substitution.actual(formal)?)?.into()))
            .collect()
    }

    pub fn arguments(
        &self,
        formula: &Expr,
        quant: &Quantifier<'_>,
        order: &[String],
        args: &Value,
        actuals: &[String],
        fact: &str,
    ) -> Option<Vec<String>> {
        let args = crate::session::observations::roots(args)?;
        let source = self.doc.decls.iter().find(|decl| decl.name == fact)?;
        let sorts = leading_sorts(formula);
        if args.len() != quant.binders.len()
            || args.len() != sorts.len()
            || actuals.len() != source.sort_params.len()
        {
            return None;
        }
        let formal_sorts: BTreeMap<_, _> = source
            .sort_params
            .iter()
            .map(String::as_str)
            .zip(actuals)
            .collect();
        args.iter()
            .zip(quant.binders)
            .zip(sorts)
            .enumerate()
            .map(|(i, ((arg, parameter), source_sort))| {
                let (name, native) = binder(parameter)?;
                let expected = formal_sorts
                    .get(source_sort)
                    .map_or(source_sort, |actual| actual.as_str());
                if order.get(i)?.as_str() != name || self.sort(native)? != expected {
                    return None;
                }
                self.term(arg, expected, MAX_DEPTH)
            })
            .collect()
    }

    fn term(&self, tree: &Value, expected: &str, depth: usize) -> Option<String> {
        let depth = depth.checked_sub(1)?;
        let mut app = Application::read(tree)?;
        if self.sort(app.sort)? != expected {
            return None;
        }
        if app.kind == 49167 {
            if crate::session::encode::requires_alias(app.name) {
                return None;
            }
            app.name = source_term(app.name);
        }
        match (app.kind, app.name, expected, app.args) {
            (256, "true", "Bool", []) | (257, "false", "Bool", []) => Some(app.name.into()),
            (512, name, "Int", []) if decimal(name) => Some(name.into()),
            (523, "div", "Int", [left, right]) | (525, "mod", "Int", [left, right]) => {
                let left = self.term(left, "Int", depth)?;
                let right = self.term(right, "Int", depth)?;
                let function = if app.kind == 523 {
                    "divEuclid"
                } else {
                    "remEuclid"
                };
                Some(format!("{function}({left}, {right})"))
            }
            (49167, name, _, _) if Applied::parse(name)?.args.is_empty() => {
                if let Some(sort) = self.goal.locals.get(name) {
                    return (sort == expected && app.args.is_empty()).then(|| name.into());
                }
                self.application(&app, expected, depth)
            }
            _ => None,
        }
    }

    fn application(&self, app: &Application<'_>, expected: &str, depth: usize) -> Option<String> {
        if self.generic_functions.contains(app.name) {
            return None;
        }
        let (domain, out) = self.goal.signatures.get(app.name)?;
        if out != expected || app.args.len() != domain.len() {
            return None;
        }
        if domain.is_empty() {
            return Some(app.name.into());
        }
        let args = app
            .args
            .iter()
            .zip(domain)
            .map(|(arg, sort)| self.term(arg, sort, depth))
            .collect::<Option<Vec<_>>>()?;
        Some(format!("{}({})", app.name, args.join(", ")))
    }
}

fn decimal(name: &str) -> bool {
    let digits = name.strip_prefix('-').unwrap_or(name);
    name == "0"
        || !digits.is_empty()
            && digits.len() <= 256
            && !digits.starts_with('0')
            && digits.bytes().all(|byte| byte.is_ascii_digit())
}
