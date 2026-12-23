use super::super::Env;
use crate::syntax::{Applied, Constructor, word};
use std::borrow::Cow;
use std::collections::BTreeMap;

const INSTANCE_BYTES: usize = 1024 * 1024;

impl Env {
    pub(in crate::core::environment) fn sort_in(
        &self,
        name: &str,
        mut local: impl FnMut(&str) -> bool,
    ) -> bool {
        sort_form(name, &mut |head| {
            self.sort_arity(head).or_else(|| local(head).then_some(0))
        })
    }

    pub(super) fn sort_arity(&self, head: &str) -> Option<usize> {
        if self.is_declared_sort(head) || word::width(head).is_some() {
            Some(0)
        } else {
            self.datatype_params.get(head).map(Vec::len)
        }
    }

    pub fn constructors(&self, sort: &str) -> Option<Cow<'_, [Constructor]>> {
        let head = Applied::owner(sort);
        let constructors = self.datatypes.get(head)?;
        if let Some(params) = self.datatype_params.get(head) {
            if !self.is_sort(sort) {
                return None;
            }
            let actual = Applied::parse(sort)?;
            instantiate(constructors, params, &actual).map(Cow::Owned)
        } else {
            (sort == head).then_some(Cow::Borrowed(constructors.as_slice()))
        }
    }

    pub(crate) fn is_datatype(&self, sort: &str) -> bool {
        self.datatypes.contains_key(Applied::owner(sort)) && self.is_sort(sort)
    }
}

pub(super) fn sort_form(name: &str, arity: &mut impl FnMut(&str) -> Option<usize>) -> bool {
    if !name.contains('[') {
        return arity(name) == Some(0);
    }
    if name.len() > Applied::MAX_BYTES {
        return false;
    }
    let Some(sort) = Applied::parse(name) else {
        return false;
    };
    arity(sort.head) == Some(sort.args.len()) && sort.args.iter().all(|arg| sort_form(arg, arity))
}

pub(super) fn visit_sort(name: &str, visit: &mut impl FnMut(&Applied<'_>) -> bool) -> bool {
    if name.len() > Applied::MAX_BYTES {
        return false;
    }
    let Some(sort) = Applied::parse(name) else {
        return false;
    };
    visit(&sort) && sort.args.iter().all(|arg| visit_sort(arg, visit))
}

pub(super) fn key(head: &str, args: &[String]) -> Option<String> {
    let mut size = head.len() + usize::from(!args.is_empty());
    for arg in args {
        size = size.checked_add(arg.len() + 1)?;
    }
    (size <= Applied::MAX_BYTES).then(|| Applied::key(head, args))
}

pub(super) fn instantiate(
    constructors: &[Constructor],
    params: &[String],
    actual: &Applied<'_>,
) -> Option<Vec<Constructor>> {
    if params.len() != actual.args.len() {
        return None;
    }
    let args: Vec<_> = actual.args.iter().map(|s| (*s).into()).collect();
    let actuals: BTreeMap<_, _> = params
        .iter()
        .map(String::as_str)
        .zip(actual.args.iter().copied())
        .collect();
    let mut bytes = INSTANCE_BYTES;
    constructors
        .iter()
        .map(|ctor| {
            let name = key(&ctor.name, &args)?;
            bytes = bytes.checked_sub(name.len() + 1)?;
            let fields = ctor
                .fields
                .iter()
                .map(|field| {
                    let field = Applied::substitute(field, &actuals)?;
                    bytes = bytes.checked_sub(field.len() + 1)?;
                    Some(field)
                })
                .collect::<Option<Vec<_>>>()?;
            Some(Constructor { name, fields })
        })
        .collect()
}
