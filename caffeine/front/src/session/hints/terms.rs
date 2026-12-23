use super::{BTreeSet, Obligation, SExpr, bindings::symbol};
use crate::session::encode::source_term;
use caffeine_kernel::syntax::Expr;

const MAX_WITNESSES_PER_USE: usize = 96;

pub(super) struct Terms<'a, F> {
    goal: &'a Obligation,
    constructors: &'a BTreeSet<&'a str>,
    witness: F,
}

impl<'a, F: Fn(&str) -> Option<&'a str>> Terms<'a, F> {
    pub fn new(goal: &'a Obligation, constructors: &'a BTreeSet<&'a str>, witness: F) -> Self {
        Self {
            goal,
            constructors,
            witness,
        }
    }

    pub fn arguments(&self, args: &[&SExpr<'_>]) -> Option<Vec<String>> {
        self.all(args.iter().copied())
    }

    fn all<'expr, 'text: 'expr>(
        &self,
        args: impl IntoIterator<Item = &'expr SExpr<'text>>,
    ) -> Option<Vec<String>> {
        args.into_iter().map(|arg| self.term(arg)).collect()
    }

    pub fn term(&self, node: &SExpr<'_>) -> Option<String> {
        if let Some(field) = self.project(node) {
            return self.term(field);
        }
        if let (Some(raw), Some(name)) = (node.atom(), symbol(node)) {
            return self.atom(name, raw == name);
        }
        let (head, args) = node.list()?.split_first()?;
        let name = symbol(head)?;
        if let ("-", [arg]) = (name, args) {
            let n = arg.atom()?;
            return decimal(n).then(|| format!("-{n}"));
        }
        let args = self.all(args)?;
        if let Some(text) = builtin(name, &args) {
            return Some(text);
        }
        if crate::session::encode::requires_alias(name) {
            return None;
        }
        let name = source_term(name);
        let (domain, _) = self.goal.signatures.get(name)?;
        if args.len() != domain.len() || name.starts_with('$') {
            return None;
        }
        Some(format!("{name}({})", args.join(", ")))
    }

    // The generated accessor has definite value only on its own constructor.
    // Never project an accessor on a variable or on a different constructor.
    fn project<'t, 's>(&self, node: &'t SExpr<'s>) -> Option<&'t SExpr<'s>> {
        let [accessor, value] = node.list()? else {
            return None;
        };
        let (ctor, field) = symbol(accessor)?
            .strip_prefix("$caffeine.field.")?
            .rsplit_once('.')?;
        let (head, args) = value.list()?.split_first()?;
        let rank = &self.goal.signatures.get(ctor)?.0;
        if self.constructors.contains(ctor)
            && symbol(head).and_then(unaliased_atom) == Some(ctor)
            && args.len() == rank.len()
        {
            args.get(field.parse::<usize>().ok()?)
        } else {
            None
        }
    }

    pub fn known_sort<'t>(&'t self, node: &SExpr<'_>) -> Option<&'t str> {
        if let Some(field) = self.project(node) {
            return self.known_sort(field);
        }
        if let Some(name) = symbol(node) {
            let resolved = (self.witness)(name).or_else(|| unaliased_atom(name))?;
            return match resolved {
                "true" | "false" => Some("Bool"),
                n if decimal(n.strip_prefix('-').unwrap_or(n)) => Some("Int"),
                n => self
                    .goal
                    .locals
                    .get(n)
                    .or_else(|| self.goal.signatures.get(n).map(|(_, sort)| sort))
                    .map(String::as_str),
            };
        }
        let (head, args) = node.list()?.split_first()?;
        let name = symbol(head)?;
        match name {
            "+" | "*" | "-" => Some("Int"),
            "div" | "mod" => (args.len() == 2).then_some("Int"),
            _ if crate::session::encode::requires_alias(name) => None,
            "not" | "and" | "or" | "=>" | "=" | "<" | ">" | "<=" | ">=" => Some("Bool"),
            _ => self
                .goal
                .signatures
                .get(source_term(name))
                .map(|(_, sort)| sort.as_str()),
        }
    }

    fn atom(&self, name: &str, plain: bool) -> Option<String> {
        if let Some(witness) = (self.witness)(name) {
            return Some(witness.into());
        }
        let name = unaliased_atom(name)?;
        if (plain
            && (decimal(name.strip_prefix('-').unwrap_or(name))
                || matches!(name, "true" | "false")))
            || self.goal.locals.contains_key(name)
            || self
                .goal
                .signatures
                .get(name)
                .is_some_and(|(args, _)| args.is_empty())
        {
            Some(name.into())
        } else {
            None
        }
    }
}

fn unaliased_atom(name: &str) -> Option<&str> {
    (!crate::session::encode::requires_alias(name)).then_some(source_term(name))
}

pub(super) fn fresh_application<'a>(node: &SExpr<'a>) -> Option<&'a str> {
    let (head, args) = node.list()?.split_first()?;
    let name = symbol(head)?;
    let (stem, number) = name.rsplit_once('!')?;
    (!args.is_empty() && !stem.is_empty() && decimal(number)).then_some(name)
}

fn decimal(name: &str) -> bool {
    !name.is_empty() && name.bytes().all(|c| c.is_ascii_digit())
}

fn builtin(name: &str, args: &[String]) -> Option<String> {
    match (name, args) {
        ("not", [value]) => Some(format!("(not {value})")),
        ("ite", [guard, yes, no]) => Some(format!("(if {guard} then {yes} else {no})")),
        ("=>", [a, b]) => Some(format!("({a} implies {b})")),
        ("div", [a, b]) => Some(format!("divEuclid({a}, {b})")),
        ("mod", [a, b]) => Some(format!("remEuclid({a}, {b})")),
        ("=" | "+" | "*" | "<" | ">" | "<=" | ">=" | "or" | "and", [a, b]) => {
            Some(format!("({a} {name} {b})"))
        }
        _ => None,
    }
}

pub(super) fn witnesses_after(formula: &Expr, args: usize) -> Option<usize> {
    witness_sorts_after(formula, args).map(|sorts| sorts.len())
}

pub(super) fn leading_sorts(mut formula: &Expr) -> Vec<&str> {
    let mut sorts = Vec::new();
    while let Expr::Forall(param, body) = formula {
        sorts.push(param.sort.as_str());
        formula = body;
    }
    sorts
}

pub(super) fn witness_sorts_after(mut formula: &Expr, args: usize) -> Option<Vec<&str>> {
    for _ in 0..args {
        let Expr::Forall(_, body) = formula else {
            return None;
        };
        formula = body;
    }
    let mut sorts = Vec::new();
    witness_sorts(formula, true, &mut sorts)?;
    Some(sorts)
}

// Mirror only the syntactic polarity used by CLOSE-WITNESS. Replay alone
// decides whether the specialization and generated names produce valid uses.
fn witness_sorts<'a>(formula: &'a Expr, positive: bool, sorts: &mut Vec<&'a str>) -> Option<()> {
    match formula {
        Expr::Forall(_, _) if positive => None,
        Expr::Forall(param, body) => {
            if sorts.len() == MAX_WITNESSES_PER_USE {
                return None;
            }
            sorts.push(&param.sort);
            witness_sorts(body, positive, sorts)
        }
        Expr::Or(left, right) => {
            witness_sorts(left, positive, sorts)?;
            witness_sorts(right, positive, sorts)
        }
        Expr::Imp(left, right) => {
            witness_sorts(left, !positive, sorts)?;
            witness_sorts(right, positive, sorts)
        }
        Expr::Eq(left, right) => (ground(left) && ground(right)).then_some(()),
        Expr::App(_, args) => args.iter().all(ground).then_some(()),
        Expr::Name(_) | Expr::False => Some(()),
    }
}

fn ground(formula: &Expr) -> bool {
    match formula {
        Expr::Forall(..) => false,
        Expr::Eq(left, right) | Expr::Or(left, right) | Expr::Imp(left, right) => {
            ground(left) && ground(right)
        }
        Expr::App(_, args) => args.iter().all(ground),
        Expr::Name(_) | Expr::False => true,
    }
}
