//! SORT-FORM and SORT-GEN. A spec's sort variables are rigid throughout
//! replay of its component. Only a closed scheme survives admission.
//! [CohenJohnsonFreyd2024] Cohen & Johnson-Freyd, A Formalization of Core
//! Why3 in Coq (2024), §§3–4 and Thm 6.1. In addition to monomorphic
//! refutation we require freshness under any valuation of the parameters.
use super::{Theory, Unit};
use crate::core::Env;
use crate::syntax::{Applied, Decl, DeclKind};
use crate::{Names, Result};

impl Theory {
    pub(super) fn open_parameters(&mut self, unit: &Unit<'_>) -> Result<()> {
        let first = match unit {
            Unit::Ordinary(declarations) => {
                for decl in *declarations {
                    self.validate_parameters(decl)?;
                }
                &declarations[0]
            }
            Unit::Recursive(members) => {
                for decl in members {
                    self.validate_parameters(decl)?;
                    if decl.sort_params != members[0].sort_params {
                        return Err(decl.pos.error(
                            "recursive specs must bind the same sort parameters in the same order",
                        ));
                    }
                }
                members[0]
            }
        };
        if matches!(first.kind, DeclKind::Theorem { .. } | DeclKind::Axiom(..)) {
            self.env.set_rigids(&first.sort_params);
        }
        Ok(())
    }

    fn validate_parameters(&self, d: &Decl) -> Result<()> {
        let name = d.name.as_str();
        if Env::reserved_real_name(name)
            && !(name == "Real" && matches!(d.kind, DeclKind::Sort))
            && !(name.starts_with("$real.") && matches!(d.kind, DeclKind::Function(..)))
        {
            return Err(d.pos.error(format!("reserved declaration name `{name}`")));
        }
        if let DeclKind::Theorem { params, .. } | DeclKind::Axiom(params, _) = &d.kind
            && let Some(param) = params.iter().find(|p| Env::reserved_real_name(&p.name))
        {
            return Err(d
                .pos
                .error(format!("reserved parameter name `{}`", param.name)));
        }
        if d.name.contains(['[', ']', ','])
            || matches!(&d.kind, DeclKind::Data(cs) if cs.iter().any(|c| c.name.contains(['[', ']', ','])))
        {
            return Err(d
                .pos
                .error("declaration names cannot contain a sort application"));
        }
        if d.sort_params.len() > Applied::MAX_ARITY {
            return Err(d
                .pos
                .error(format!("at most {} sort parameters", Applied::MAX_ARITY)));
        }
        if d.sort_params.is_empty() || matches!(d.kind, DeclKind::Function(..)) {
            return Ok(());
        }
        if !matches!(
            d.kind,
            DeclKind::Theorem { .. } | DeclKind::Axiom(..) | DeclKind::Data(_)
        ) || Applied::parse(&d.name).is_none()
        {
            return Err(d.pos.error("unsupported declaration with sort parameters"));
        }
        let mut seen = Names::new();
        for formal in &d.sort_params {
            if Applied::parse(formal).is_none_or(|p| !p.args.is_empty())
                || matches!(formal.as_str(), "Int" | "Real")
                || formal == &d.name
                || self.known(formal)
                || !seen.insert(formal.clone())
            {
                return Err(d
                    .pos
                    .error(format!("expected a fresh sort parameter, found '{formal}'")));
            }
        }
        Ok(())
    }
}
