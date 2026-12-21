//! Encode a checked obligation, retaining source binders where capture permits.
use caffeine_kernel::syntax::{Decl, DeclKind, Expr, Param};
use std::collections::BTreeMap;

pub fn symbol(s: &str) -> String {
    if s.starts_with("$ite") {
        return "ite".into();
    }
    if let Some(int) = s.strip_prefix("$int.") {
        return match int {
            "add" => "+",
            "lt" => "<",
            "gt" => ">",
            "le" => "<=",
            "ge" => ">=",
            numeral if numeral.starts_with('-') => return format!("(- {})", &numeral[1..]),
            numeral => numeral,
        }
        .into();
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

pub struct Formula<'a> {
    pub reserved: &'a std::collections::BTreeSet<String>,
    pub order: std::cell::RefCell<Vec<String>>,
    pub label: &'a str,
    pub source: &'a [Param],
    pub patterns: &'a [Vec<Expr>],
}

type Scope = BTreeMap<String, String>;

fn free(e: &Expr, name: &str) -> bool {
    match e {
        Expr::False => false,
        Expr::Name(n) => n == name,
        Expr::App(_, xs) => xs.iter().any(|x| free(x, name)),
        Expr::Eq(a, b) | Expr::Imp(a, b) | Expr::Or(a, b) => free(a, name) || free(b, name),
        Expr::Forall(p, b) => p.name != name && free(b, name),
    }
}

impl Formula<'_> {
    pub fn encode(&self, expr: &Expr) -> String {
        self.expr(expr, &Scope::new(), true)
    }

    fn expr(&self, expr: &Expr, scope: &Scope, labelled: bool) -> String {
        let child = |x| self.expr(x, scope, labelled);
        match expr {
            Expr::False => "false".into(),
            Expr::Name(n) => symbol(scope.get(n).unwrap_or(n)),
            Expr::App(f, args) if args.is_empty() => symbol(f),
            Expr::App(f, args) => {
                let args = args.iter().map(child).collect::<Vec<_>>().join(" ");
                format!("({} {args})", symbol(f))
            }
            Expr::Eq(a, b) => format!("(= {} {})", child(a), child(b)),
            Expr::Imp(a, b) if **b == Expr::False => format!("(not {})", child(a)),
            Expr::Imp(a, b) => format!("(=> {} {})", child(a), child(b)),
            Expr::Or(a, b) => format!("(or {} {})", child(a), child(b)),
            Expr::Forall(..) => self.quantifier(expr, scope, labelled),
        }
    }

    fn quantifier(&self, mut body: &Expr, parent: &Scope, labelled: bool) -> String {
        let mut scope = parent.clone();
        let mut bs = Vec::new();
        let mut triggers = Scope::new();
        while let Expr::Forall(p, inner) = body {
            let source = self.source.get(self.order.borrow().len());
            let name = source
                .filter(|src| src.sort == p.sort)
                .map_or(&p.name, |src| &src.name);
            let mut fresh = name.clone();
            // A solver snapshot declares case locals at file scope. Alpha-rename
            // before the run so copying the exact capture never shadows them.
            while self.reserved.contains(&fresh)
                || self.order.borrow().contains(&fresh)
                || (fresh != p.name && free(body, &fresh))
            {
                fresh.push('_');
            }
            let name = &fresh;
            if let Some(src) = source {
                triggers.insert(src.name.clone(), name.clone());
            }
            self.order.borrow_mut().push(name.clone());
            scope.insert(p.name.clone(), name.clone());
            bs.push(format!("({} {})", symbol(name), symbol(&p.sort)));
            body = inner;
        }
        let mut text = self.expr(body, &scope, !self.label.is_empty());
        if labelled && !self.label.is_empty() {
            let mut attributes = String::new();
            for group in self.patterns.iter().filter(|_| parent.is_empty()) {
                let terms = group
                    .iter()
                    .map(|p| self.expr(p, &triggers, false))
                    .collect::<Vec<_>>()
                    .join(" ");
                attributes.push_str(&format!(" :pattern ({terms})"));
            }
            text = format!("(! {text}{attributes} :qid {})", symbol(self.label));
        }
        format!("(forall ({}) {text})", bs.join(" "))
    }
}
