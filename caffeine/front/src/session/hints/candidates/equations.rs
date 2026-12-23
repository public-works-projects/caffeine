use super::{BTreeMap, BTreeSet, Expr, Obligation};
use caffeine_kernel::syntax::Applied;

pub(super) fn application(name: &str, args: &[String]) -> String {
    if args.is_empty() {
        format!("use {name}")
    } else {
        format!("use {name}({})", args.join(", "))
    }
}

/// The admitted clause supplies membership, binder order and constructor shape.
/// The original fact ID stays on the candidate for permissions and event accounting.
pub(super) fn canonical(
    goal: &Obligation,
    constructors: &BTreeSet<&str>,
    fact: &str,
    args: &[String],
) -> Option<String> {
    if goal.hypotheses.contains_key(fact) {
        return None;
    }
    let (owner, _) = goal
        .definitions
        .iter()
        .find(|(_, clauses)| clauses.iter().any(|id| id == fact))?;
    let mut formula = goal.globals.get(fact)?;
    let mut bindings = BTreeMap::new();
    for arg in args {
        let Expr::Forall(param, body) = formula else {
            return None;
        };
        bindings.insert(param.name.as_str(), arg.as_str());
        formula = body;
    }
    // Directional facts have an implication body, even when they have the
    // same definition owner and leading binder types as an equality.
    let Expr::Eq(lhs, _) = formula else {
        return None;
    };
    let patterns = match lhs.as_ref() {
        Expr::Name(name) if name == owner => &[][..],
        Expr::App(name, args) if name == owner => args.as_slice(),
        _ => return None,
    };
    let args = patterns
        .iter()
        .map(|p| argument(p, &mut bindings, constructors))
        .collect::<Option<Vec<_>>>()?;
    bindings.is_empty().then(|| application(owner, &args))
}

fn argument<'a>(
    pattern: &'a Expr,
    bindings: &mut BTreeMap<&'a str, &str>,
    constructors: &BTreeSet<&str>,
) -> Option<String> {
    match pattern {
        Expr::Name(name) => bindings
            .remove(name.as_str())
            .map(str::to_owned)
            .or_else(|| {
                constructors
                    .contains(Applied::owner(name))
                    .then(|| name.clone())
            }),
        Expr::App(ctor, fields) if constructors.contains(Applied::owner(ctor)) => {
            let fields = fields
                .iter()
                .map(|field| match field {
                    Expr::Name(name) => bindings.remove(name.as_str()),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?;
            Some(format!("{ctor}({})", fields.join(", ")))
        }
        _ => None,
    }
}
