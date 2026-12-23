//! SORT-FORM and SORT-APP. [BarrettEtAlSMTLIB27] Barrett, Fontaine and Tinelli,
//! The SMT-LIB Standard 2.7 (2026), §§3.5 and 4.2.3–4. Use closed flat
//! ranks and simultaneous specialization. [BlanchettePaskevich2013]
//! Blanchette and Paskevich, TFF1: The TPTP Typed First-Order Form with
//! Rank-1 Polymorphism (2013), §§2–3 and 5.1. Require explicit actuals
//! and exclude phantom formals in this fragment.
use super::{BOOL, Env, Signature, reserved_rank_name};
use crate::syntax::{Applied, Decl, Error, Pos, word};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn bare_name(name: &str) -> bool {
    !name.contains(['[', ']', ',']) && Applied::parse(name).is_some()
}

impl Env {
    pub(super) fn declare_rank(
        &mut self,
        decl: &Decl,
        inputs: &[String],
        output: &str,
        fact_exists: impl Fn(&str) -> bool,
    ) -> Result<(), Error> {
        let Decl {
            name,
            pos,
            sort_params,
            ..
        } = decl;
        let builtin = reserved_rank_name(name);
        if builtin && !sort_params.is_empty() {
            return Err(pos.error("reserved builtin symbols cannot have sort parameters"));
        }
        if !builtin && !bare_name(name) {
            return Err(pos.error(format!("invalid function name `{name}`")));
        }
        let formals = self.rank_formals(decl, fact_exists)?;
        // A signature cannot capture a rigid from an enclosing proof.
        let mut used = BTreeSet::new();
        for sort in inputs.iter().map(String::as_str).chain([output]) {
            let well_formed = self.sort_in(sort, |leaf| {
                let Some(formal) = formals.get(leaf) else {
                    return false;
                };
                used.insert(*formal);
                true
            });
            if !well_formed {
                return Err(pos.error(format!("unknown sort `{sort}`")));
            }
        }
        if let Some(phantom) = formals.difference(&used).next() {
            return Err(pos.error(format!(
                "sort parameter `{phantom}` does not occur in the rank"
            )));
        }
        if !sort_params.is_empty() {
            self.rank_params.insert(name.clone(), sort_params.clone());
        }
        self.signatures.insert(
            name.clone(),
            Signature {
                inputs: inputs.to_vec(),
                output: output.into(),
            },
        );
        Ok(())
    }

    fn rank_formals<'a>(
        &self,
        decl: &'a Decl,
        fact_exists: impl Fn(&str) -> bool,
    ) -> Result<BTreeSet<&'a str>, Error> {
        let mut seen = BTreeSet::new();
        for param in &decl.sort_params {
            if !bare_name(param)
                || param == "Int"
                || Self::reserved_numeric_name(param)
                || param == &decl.name
                || self.known(param)
                || fact_exists(param)
            {
                return Err(decl.pos.error(format!("invalid sort parameter `{param}`")));
            }
            if !seen.insert(param.as_str()) {
                return Err(decl
                    .pos
                    .error(format!("duplicate sort parameter `{param}`")));
            }
        }
        Ok(seen)
    }

    pub(super) fn rank(&self, name: &str, pos: Pos) -> Result<Cow<'_, Signature>, Error> {
        if let Some(rank) = self.signatures.get(name) {
            if let Some(params) = self.rank_params.get(name) {
                return Err(sort_arity(pos, name, params.len(), 0));
            }
            return Ok(Cow::Borrowed(rank));
        }
        if name.contains('[') && name.len() > Applied::MAX_BYTES {
            return Err(pos.error("sort application size limit exceeded"));
        }
        if let Some(sort) = name.strip_prefix("$ite.")
            && (self.rigids().iter().any(|rigid| rigid == sort)
                || sort.contains('[') && self.is_datatype(sort)
                || word::width(sort).is_some())
        {
            return Ok(Cow::Owned(Signature {
                inputs: vec![BOOL.into(), sort.into(), sort.into()],
                output: sort.into(),
            }));
        }
        let unknown = || pos.error(format!("unknown term or function `{name}`"));
        let applied = Applied::parse(name).ok_or_else(unknown)?;
        let rank = self.signatures.get(applied.head).ok_or_else(unknown)?;
        let params = self
            .rank_params
            .get(applied.head)
            .map_or(&[][..], Vec::as_slice);
        self.specialize_rank(applied, rank, params, pos)
            .map(Cow::Owned)
    }

    fn specialize_rank(
        &self,
        applied: Applied<'_>,
        rank: &Signature,
        params: &[String],
        pos: Pos,
    ) -> Result<Signature, Error> {
        // Validate the entire tuple before specializing the admitted rank.
        if applied.args.len() != params.len() {
            return Err(sort_arity(
                pos,
                applied.head,
                params.len(),
                applied.args.len(),
            ));
        }
        for sort in &applied.args {
            self.require_sort(sort, pos)?;
        }
        let actuals: BTreeMap<_, _> = params
            .iter()
            .map(String::as_str)
            .zip(applied.args)
            .collect();
        let specialize = |sort: &String| {
            Applied::substitute(sort, &actuals)
                .ok_or_else(|| pos.error("sort application size limit exceeded"))
        };
        Ok(Signature {
            inputs: rank
                .inputs
                .iter()
                .map(specialize)
                .collect::<Result<_, _>>()?,
            output: specialize(&rank.output)?,
        })
    }

    pub(crate) fn applied_rank(&self, name: &str) -> Option<(Vec<String>, String)> {
        if self.signatures.contains_key(name) {
            return None;
        }
        let rank = self.rank(name, Pos::default()).ok()?.into_owned();
        Some((rank.inputs, rank.output))
    }
}

fn sort_arity(pos: Pos, name: &str, expected: usize, actual: usize) -> Error {
    pos.error(format!(
        "`{name}` expects {expected} sort arguments, got {actual}"
    ))
}

#[cfg(test)]
mod tests;
