//! Encode a checked obligation, retaining source binders where capture permits.
mod view;

use self::view::Text;
use super::pattern::Prepared;
use caffeine_kernel::syntax::{Decl, DeclKind, Expr, Param};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn symbol(s: &str) -> String {
    if let Some(op) = view::int_operator(s) {
        return op.into();
    }
    if let Some(numeral) = s.strip_prefix("$int.") {
        // The worker's scanner recognizes signed atoms. A unary minus
        // application would change the numeral's shape in the parsed capture.
        return numeral.into();
    }
    if s.is_ascii() && !matches!(s, "let" | "as" | "par" | "match" | "_" | "!") {
        s.into()
    } else {
        format!("|{s}|")
    }
}

pub fn binders(decls: &[Decl], formula: &Expr) -> Vec<Param> {
    let mut names = Vec::new();
    // This is a naming hint, independent of the kernel's normalization.
    // Follow ordinary definition bodies through the earlier declaration
    // prefix. Bound the work even for a chain that duplicates its inputs.
    let mut pending = vec![(decls, formula)];
    for _ in 0..4096 {
        let Some((prefix, body)) = pending.pop() else {
            return names;
        };
        match body {
            Expr::Forall(p, b) => {
                names.push(p.clone());
                pending.push((prefix, b));
            }
            Expr::Imp(a, b) | Expr::Or(a, b) | Expr::Eq(a, b) => {
                pending.push((prefix, b));
                pending.push((prefix, a));
            }
            Expr::Name(f) | Expr::App(f, _) => {
                if let Some((i, d)) = prefix.iter().enumerate().find(|(_, d)| d.name == *f)
                    && let DeclKind::Def(_, _, eq) = &d.kind
                    && eq.len() == 1
                    && matches!(&eq[0].lhs,Expr::App(_,ps) if ps.iter().all(|p|matches!(p,Expr::Name(_))))
                {
                    pending.push((&prefix[..i], &eq[0].rhs));
                } else if let Expr::App(_, args) = body {
                    pending.extend(args.iter().rev().map(|a| (prefix, a)));
                }
            }
            _ => {}
        }
    }
    Vec::new()
}

pub(super) struct Formula<'a> {
    reserved: &'a BTreeSet<String>,
    definitions: &'a BTreeSet<String>,
    label: &'a str,
    source: &'a [Param],
    patterns: &'a Prepared<'a>,
    pub order: Vec<String>,
    pub aliases: Vec<String>,
    pub uses_definition: bool,
}

type Scope = BTreeMap<String, String>;

fn free(e: &Expr, name: &str) -> bool {
    match e {
        Expr::False => false,
        Expr::Name(n) => n == name,
        Expr::App(f, xs) => f == name || xs.iter().any(|x| free(x, name)),
        Expr::Eq(a, b) | Expr::Imp(a, b) | Expr::Or(a, b) => free(a, name) || free(b, name),
        Expr::Forall(p, b) => p.name != name && free(b, name),
    }
}

impl Formula<'_> {
    pub fn new<'a>(
        reserved: &'a BTreeSet<String>,
        definitions: &'a BTreeSet<String>,
        label: &'a str,
        source: &'a [Param],
        patterns: &'a Prepared<'a>,
    ) -> Formula<'a> {
        Formula {
            reserved,
            definitions,
            label,
            source,
            patterns,
            order: Vec::new(),
            aliases: Vec::new(),
            uses_definition: false,
        }
    }

    pub fn encode(&mut self, expr: &Expr) -> (String, String) {
        let text = self.expr(expr, &Scope::new(), true, true);
        (text.smt, text.caffeine)
    }

    fn expr(&mut self, expr: &Expr, scope: &Scope, labelled: bool, root: bool) -> Text {
        let mut child = |x| self.expr(x, scope, labelled, false);
        match expr {
            Expr::False => Text::name("false"),
            Expr::Name(n) => {
                if let Some(bound) = scope.get(n) {
                    Text::name(bound)
                } else {
                    self.uses_definition |= self.definitions.contains(n);
                    Text::name(n)
                }
            }
            Expr::App(f, args) => {
                let args = args.iter().map(child).collect::<Vec<_>>();
                self.uses_definition |= self.definitions.contains(f);
                Text::application(f, &args)
            }
            Expr::Eq(a, b) => Text::infix("=", "=", child(a), child(b)),
            Expr::Imp(a, b) if **b == Expr::False => child(a).negate(),
            Expr::Imp(a, b) => Text::infix("=>", "implies", child(a), child(b)),
            Expr::Or(a, b) => Text::infix("or", "or", child(a), child(b)),
            Expr::Forall(..) => self.quantifier(expr, scope, labelled, root),
        }
    }

    fn binder(&mut self, param: &Param, body: &Expr, triggers: &mut Scope) -> String {
        let index = self.order.len();
        let source = self
            .patterns
            .binders
            .get(index)
            .or_else(|| self.source.get(index));
        let name = source
            .filter(|src| src.sort == param.sort)
            .map_or(&param.name, |src| &src.name);
        let mut fresh = name.clone();
        // Snapshots declare case locals at file scope. Alpha-rename before
        // solving so copying the capture never shadows those declarations.
        while self.reserved.contains(&fresh)
            || self.order.contains(&fresh)
            || (fresh != param.name && free(body, &fresh))
        {
            fresh.push('_');
        }
        if fresh != *name {
            self.aliases.push(format!("binder {name} → {fresh}"));
        }
        if let Some(src) = source {
            triggers.insert(src.name.clone(), fresh.clone());
        }
        self.order.push(fresh.clone());
        fresh
    }

    fn quantifier(&mut self, mut body: &Expr, parent: &Scope, labelled: bool, root: bool) -> Text {
        let mut scope = parent.clone();
        let mut binders = Vec::new();
        let mut triggers = Scope::new();
        // Adjacent inner quantifiers must not acquire an outer rule's trigger.
        let max = if root && !self.patterns.groups.is_empty() {
            self.patterns.binders.len()
        } else {
            usize::MAX
        };
        while let Expr::Forall(p, inner) = body
            && binders.len() < max
        {
            let name = self.binder(p, body, &mut triggers);
            scope.insert(p.name.clone(), name.clone());
            binders.push((name, p.sort.as_str()));
            body = inner;
        }
        let text = self.expr(body, &scope, labelled, false);
        let label = (labelled && !self.label.is_empty()).then_some(self.label);
        let mut groups = Vec::new();
        if root && label.is_some() {
            for group in &self.patterns.groups {
                groups.push(
                    group
                        .iter()
                        .map(|p| self.expr(p, &triggers, false, false))
                        .collect(),
                );
            }
        }
        text.forall(&binders, label, &groups)
    }
}
