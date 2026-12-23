use super::numbers::division_head;
use caffeine_kernel::syntax::{Applied, Decl, DeclKind, Equation, Expr};
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Catalog<'a> {
    pub(super) definitions: BTreeMap<&'a str, &'a [Equation]>,
    constructors: BTreeSet<&'a str>,
    sensitive: BTreeSet<&'a str>,
}

impl<'a> Catalog<'a> {
    pub(super) fn new(decls: &'a [Decl], budget: &mut usize) -> Result<Self, ()> {
        let mut catalog = Self {
            definitions: BTreeMap::new(),
            constructors: BTreeSet::new(),
            sensitive: BTreeSet::new(),
        };
        for decl in decls {
            spend(budget, 1)?;
            match &decl.kind {
                DeclKind::Def(_, _, equations) => {
                    catalog.definitions.insert(&decl.name, equations);
                }
                DeclKind::Data(ctors) => {
                    spend(budget, ctors.len())?;
                    catalog
                        .constructors
                        .extend(ctors.iter().map(|c| c.name.as_str()));
                }
                _ => (),
            }
        }
        catalog.find_sensitive(budget)?;
        Ok(catalog)
    }

    fn find_sensitive(&mut self, budget: &mut usize) -> Result<(), ()> {
        let mut callers = BTreeMap::<_, BTreeSet<_>>::new();
        for (&name, &equations) in &self.definitions {
            for eq in equations {
                visit(&eq.rhs, budget, |head| {
                    if division_head(head) {
                        self.sensitive.insert(name);
                    } else if self.definitions.contains_key(head) {
                        callers.entry(head).or_default().insert(name);
                    }
                })?;
            }
        }
        let mut reverse = self.sensitive.iter().copied().collect::<Vec<_>>();
        while let Some(callee) = reverse.pop() {
            for &caller in callers.get(callee).into_iter().flatten() {
                spend(budget, 1)?;
                if self.sensitive.insert(caller) {
                    reverse.push(caller);
                }
            }
        }
        Ok(())
    }

    pub(super) fn relevant(&self, expr: &Expr, budget: &mut usize) -> Result<bool, ()> {
        let mut found = false;
        visit(expr, budget, |head| {
            found |= division_head(head) || self.sensitive.contains(head);
        })?;
        Ok(found)
    }

    pub(super) fn constructor(&self, head: &str) -> bool {
        self.constructors.contains(Applied::owner(head))
    }

    pub(super) fn formals(&self, lhs: &'a Expr) -> impl Iterator<Item = &'a str> {
        let patterns = match lhs {
            Expr::App(_, args) => args.as_slice(),
            _ => &[],
        };
        patterns
            .iter()
            .flat_map(move |arg| match arg {
                Expr::Name(name) if !self.constructor(name) => std::slice::from_ref(arg),
                Expr::App(_, fields) => fields.as_slice(),
                _ => &[],
            })
            .filter_map(variable)
    }
}

pub(super) fn variable(expr: &Expr) -> Option<&str> {
    if let Expr::Name(name) = expr {
        Some(name)
    } else {
        None
    }
}

pub(super) fn visit<'a>(
    root: &'a Expr,
    budget: &mut usize,
    mut visit_head: impl FnMut(&'a str),
) -> Result<(), ()> {
    let mut pending = vec![root];
    while let Some(expr) = pending.pop() {
        spend(budget, 1)?;
        match expr {
            Expr::Name(head) => visit_head(head),
            Expr::App(head, args) => {
                if args.len().saturating_add(pending.len()) > *budget {
                    return Err(());
                }
                visit_head(head);
                pending.extend(args);
            }
            Expr::Eq(a, b) | Expr::Imp(a, b) | Expr::Or(a, b) => {
                pending.extend([a.as_ref(), b.as_ref()]);
            }
            Expr::Forall(_, body) => pending.push(body),
            Expr::False => (),
        }
    }
    Ok(())
}

pub(super) fn spend(budget: &mut usize, amount: usize) -> Result<(), ()> {
    *budget = budget.checked_sub(amount).ok_or(())?;
    Ok(())
}
