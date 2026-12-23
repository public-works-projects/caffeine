//! An SMT rank family keeps its declaration identity through every use.
//! [BarrettEtAlSMTLIB27] §§3.5–3.6.3 and Figure 5.3 specify ranks and
//! result ascriptions. [BlanchettePaskevich2013] §5.1 explains why the
//! rank cannot distinguish actuals that are absent from the entire rank.
use super::{symbol, term_symbol};
use caffeine_kernel::syntax::Applied;
use std::collections::BTreeMap;

pub(in crate::session) type SortNames = BTreeMap<String, String>;

pub(in crate::session) struct SortView<'a> {
    pub native: &'a SortNames,
    pub source: &'a SortNames,
    pub metadata: bool,
}

pub(in crate::session) fn sort_source(sort: &str, names: &SortNames) -> String {
    if names.is_empty() {
        return sort.into();
    }
    if let Some(renamed) = names.get(sort) {
        return renamed.clone();
    }
    if let Some(applied) = Applied::parse(sort)
        && !applied.args.is_empty()
    {
        let args = applied
            .args
            .iter()
            .map(|arg| sort_source(arg, names))
            .collect::<Vec<_>>();
        return Applied::key(applied.head, &args);
    }
    sort.into()
}

pub(in crate::session) fn sort_smt(sort: &str, names: &SortNames) -> String {
    if let Some(width) = caffeine_kernel::syntax::word::width(sort) {
        return format!("(_ BitVec {width})");
    }
    if let Some(sort) = names.get(sort) {
        return symbol(sort);
    }
    match sort.contains('[').then(|| Applied::parse(sort)).flatten() {
        Some(applied) if !applied.args.is_empty() => {
            let args = applied
                .args
                .iter()
                .map(|arg| sort_smt(arg, names))
                .collect::<Vec<_>>();
            format!("({} {})", symbol(applied.head), args.join(" "))
        }
        _ => symbol(sort),
    }
}

pub(in crate::session) struct Scheme {
    params: Vec<String>,
    domain: Vec<String>,
    range: String,
    ascription: bool,
}

fn occurs(formal: &str, sort: &str) -> bool {
    formal == sort
        || Applied::parse(sort).is_some_and(|sort| sort.args.iter().any(|arg| occurs(formal, arg)))
}

impl Scheme {
    pub(in crate::session) fn new(
        name: &str,
        params: &[String],
        domain: &[String],
        range: &str,
    ) -> Result<Self, String> {
        let mut ascription = false;
        for param in params {
            if !domain.iter().any(|sort| occurs(param, sort)) {
                if !occurs(param, range) {
                    return Err(format!(
                        "Sort parameter '{param}' does not occur in the rank of '{name}'"
                    ));
                }
                ascription = true;
            }
        }
        Ok(Self {
            params: params.to_vec(),
            domain: domain.to_vec(),
            range: range.into(),
            ascription,
        })
    }

    fn specialize(&self, application: &Applied<'_>) -> Result<(Vec<String>, String), String> {
        if application.args.len() != self.params.len() {
            return Err(format!(
                "'{}' needs {} explicit sort arguments in the query",
                application.head,
                self.params.len()
            ));
        }
        let actuals = self
            .params
            .iter()
            .map(String::as_str)
            .zip(application.args.iter().copied())
            .collect();
        let actual = |sort: &str| {
            Applied::substitute(sort, &actuals).ok_or_else(|| {
                format!(
                    "Invalid or oversized specialized sort '{sort}' for '{}'",
                    application.head
                )
            })
        };
        Ok((
            self.domain
                .iter()
                .map(|sort| actual(sort))
                .collect::<Result<_, _>>()?,
            actual(&self.range)?,
        ))
    }
}

#[derive(Default)]
pub(in crate::session) struct Ranks(BTreeMap<String, Scheme>);

impl Ranks {
    pub(in crate::session) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(in crate::session) fn insert(&mut self, name: String, rank: Scheme) {
        self.0.insert(name, rank);
    }

    fn applied<'a>(&self, name: &'a str) -> Result<Option<(Applied<'a>, &Scheme)>, String> {
        if name.starts_with("$ite.") {
            return Ok(None);
        }
        if !name.contains('[') {
            if self.0.contains_key(name) {
                return Err(format!("Missing explicit sort arguments for '{name}'"));
            }
            return Ok(None);
        }
        let actual =
            Applied::parse(name).ok_or_else(|| format!("Invalid applied name '{name}'"))?;
        let scheme = self
            .0
            .get(actual.head)
            .ok_or_else(|| format!("No sort-parameter rank in the query for '{}'", actual.head))?;
        Ok(Some((actual, scheme)))
    }

    pub(in crate::session) fn specialize(
        &self,
        name: &str,
    ) -> Result<Option<(Vec<String>, String)>, String> {
        self.applied(name)?
            .map(|(actual, rank)| rank.specialize(&actual))
            .transpose()
    }

    pub(super) fn application(
        &self,
        name: &str,
        sorts: &SortView<'_>,
        arity: usize,
    ) -> Result<Option<(String, String)>, String> {
        let Some((actual, rank)) = self.applied(name)? else {
            return Ok(None);
        };
        let (domain, range) = rank.specialize(&actual)?;
        if domain.len() != arity {
            return Err(format!("Wrong argument count for '{name}' in the query"));
        }
        let head = term_symbol(actual.head);
        let smt = if rank.ascription {
            format!("(as {head} {})", sort_smt(&range, sorts.native))
        } else {
            head
        };
        Ok(Some((smt, sort_source(name, sorts.source))))
    }
}
