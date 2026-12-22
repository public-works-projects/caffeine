use super::{Obligation, SExpr, bindings::symbol};
use caffeine_kernel::syntax::Expr;

const MAX_WITNESSES_PER_USE: usize = 96;

pub(super) struct Terms<'a, F> {
    goal: &'a Obligation,
    witness: F,
}

impl<'a, F: Fn(&str) -> Option<&'a str>> Terms<'a, F> {
    pub fn new(goal: &'a Obligation, witness: F) -> Self {
        Self { goal, witness }
    }

    pub fn arguments(&self, args: &[&SExpr<'_>]) -> Option<String> {
        Some(self.all(args.iter().copied())?.join(", "))
    }

    fn all<'expr, 'text: 'expr>(
        &self,
        args: impl IntoIterator<Item = &'expr SExpr<'text>>,
    ) -> Option<Vec<String>> {
        args.into_iter().map(|arg| self.term(arg)).collect()
    }

    fn term(&self, node: &SExpr<'_>) -> Option<String> {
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
        let (domain, _) = self.goal.signatures.get(name)?;
        if args.len() != domain.len() || name.starts_with('$') {
            return None;
        }
        Some(format!("{name}({})", args.join(", ")))
    }

    fn atom(&self, name: &str, plain: bool) -> Option<String> {
        if let Some(witness) = (self.witness)(name) {
            return Some(witness.into());
        }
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

fn decimal(name: &str) -> bool {
    !name.is_empty() && name.bytes().all(|c| c.is_ascii_digit())
}

fn builtin(name: &str, args: &[String]) -> Option<String> {
    match (name, args) {
        ("not", [value]) => Some(format!("(not {value})")),
        ("ite", [guard, yes, no]) => Some(format!("(if {guard} then {yes} else {no})")),
        ("=>", [a, b]) => Some(format!("({a} implies {b})")),
        ("=" | "+" | "*" | "<" | ">" | "<=" | ">=" | "or" | "and", [a, b]) => {
            Some(format!("({a} {name} {b})"))
        }
        _ => None,
    }
}

pub(super) fn witnesses_after(mut formula: &Expr, args: usize) -> Option<usize> {
    for _ in 0..args {
        let Expr::Forall(_, body) = formula else {
            return None;
        };
        formula = body;
    }
    witness_count(formula, true).filter(|count| *count <= MAX_WITNESSES_PER_USE)
}

// Mirror only the syntactic polarity used by CLOSE-WITNESS. Replay alone
// decides whether the specialization and generated names produce valid uses.
fn witness_count(formula: &Expr, positive: bool) -> Option<usize> {
    match formula {
        Expr::Forall(_, _) if positive => None,
        Expr::Forall(_, body) => Some(1 + witness_count(body, positive)?),
        Expr::Or(left, right) => {
            Some(witness_count(left, positive)? + witness_count(right, positive)?)
        }
        Expr::Imp(left, right) => {
            Some(witness_count(left, !positive)? + witness_count(right, positive)?)
        }
        Expr::Eq(left, right) => (ground(left) && ground(right)).then_some(0),
        Expr::App(_, args) => args.iter().all(ground).then_some(0),
        Expr::Name(_) | Expr::False => Some(0),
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
