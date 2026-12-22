//! Compute the signature from the formulas actually sent to the worker.
//! In particular a declaration's mere presence must not affect binder names.
use super::{BTreeSet, Decl, DeclKind, Expr, Obligation, Query};
use crate::parser::Document;
use caffeine_kernel::syntax::Pos;
use std::collections::BTreeMap;

pub(super) struct Selection<'a> {
    pub declarations: Vec<Decl>,
    pub offered: Vec<(Pos, &'a str, &'a str)>,
    pub reserved: BTreeSet<String>,
}

#[derive(Default)]
struct Symbols {
    heads: BTreeSet<String>,
    sorts: BTreeSet<String>,
}

impl Symbols {
    fn collect(&mut self, expr: &Expr, bound: &mut Vec<String>) {
        match expr {
            Expr::Name(name) if bound.contains(name) => (),
            Expr::Name(name) => {
                self.heads.insert(name.clone());
            }
            Expr::App(f, args) => {
                self.heads.insert(f.clone());
                for arg in args {
                    self.collect(arg, bound);
                }
            }
            Expr::Forall(p, body) => {
                self.sorts.insert(p.sort.clone());
                bound.push(p.name.clone());
                self.collect(body, bound);
                bound.pop();
            }
            Expr::Eq(a, b) | Expr::Imp(a, b) | Expr::Or(a, b) => {
                self.collect(a, bound);
                self.collect(b, bound);
            }
            Expr::False => (),
        }
    }

    fn triggers(&mut self, doc: &Document, id: &str) {
        if let Some(groups) = doc.triggers.get(id) {
            let mut bound = doc
                .trigger_binders
                .get(id)
                .into_iter()
                .flatten()
                .map(|p| p.name.clone())
                .collect();
            for term in groups.iter().flatten() {
                self.collect(term, &mut bound);
            }
        }
    }

    fn close(&mut self, decls: &[Decl], goal: &Obligation) {
        for head in &self.heads {
            if let Some((domain, range)) = goal.signatures.get(head) {
                self.sorts.extend(domain.iter().cloned());
                self.sorts.insert(range.clone());
            }
        }
        let data: BTreeMap<_, _> = decls
            .iter()
            .filter_map(|d| match &d.kind {
                DeclKind::Data(ctors) => Some((&d.name, ctors)),
                _ => None,
            })
            .collect();
        let mut pending: Vec<_> = self.sorts.iter().cloned().collect();
        while let Some(sort) = pending.pop() {
            if let Some(ctors) = data.get(&sort) {
                for c in *ctors {
                    self.heads.insert(c.name.clone());
                    for s in &c.fields {
                        if self.sorts.insert(s.clone()) {
                            pending.push(s.clone());
                        }
                    }
                }
            }
        }
    }

    fn needed(&self, decl: &Decl) -> bool {
        match decl.kind {
            DeclKind::Sort | DeclKind::Data(_) => self.sorts.contains(&decl.name),
            DeclKind::Function(..) | DeclKind::Def(..) => self.heads.contains(&decl.name),
            _ => false,
        }
    }
}

impl Query {
    fn offers<'a>(
        &mut self,
        doc: &'a Document,
        goal: &'a Obligation,
        symbols: &mut Symbols,
    ) -> Result<Vec<(Pos, &'a str, &'a str)>, String> {
        let mut offered = Vec::new();
        let slot = doc
            .slots
            .iter()
            .find(|s| s.theorem == goal.theorem && s.case == goal.case);
        for (pos, name) in slot.into_iter().flat_map(|s| &s.allows) {
            let ids = goal
                .definitions
                .get(name)
                .map_or_else(|| std::slice::from_ref(name), Vec::as_slice);
            for id in ids {
                let expr = goal.globals.get(id).ok_or_else(|| {
                    format!(
                        "Line {} cannot offer '{name}'. Expected an available spec or definition.",
                        pos.line
                    )
                })?;
                offered.push((*pos, name.as_str(), id.as_str()));
                symbols.collect(expr, &mut vec![]);
                symbols.triggers(doc, id);
            }
            self.allowed.insert(name.clone(), ids.to_vec());
        }
        Ok(offered)
    }

    pub(super) fn select<'a>(
        &mut self,
        doc: &'a Document,
        goal: &'a Obligation,
    ) -> Result<Selection<'a>, String> {
        let mut symbols = Symbols::default();
        symbols.sorts.extend(goal.locals.values().cloned());
        symbols.collect(&goal.goal, &mut vec![]);
        for (name, formula) in &goal.hypotheses {
            symbols.collect(formula, &mut vec![]);
            symbols.triggers(doc, &format!("{}/{name}", goal.theorem));
        }
        for (_, _, facts) in &goal.instances {
            for fact in facts {
                symbols.collect(fact, &mut vec![]);
            }
        }
        let offered = self.offers(doc, goal, &mut symbols)?;
        symbols.close(&doc.decls, goal);
        let declarations: Vec<_> = doc
            .decls
            .iter()
            .filter(|d| symbols.needed(d))
            .cloned()
            .collect();
        for d in &declarations {
            let reason = match d.kind {
                DeclKind::Data(_) => format!("Datatype of sort {}", d.name),
                DeclKind::Sort => format!("Sort {}", d.name),
                _ => format!("Signature of {}", d.name),
            };
            self.declaration_origins.push(reason);
        }
        for (name, sort) in &goal.locals {
            self.declaration_origins
                .push(format!("Local {name} of sort {sort}"));
        }
        let mut reserved = symbols.heads;
        reserved.extend(symbols.sorts);
        reserved.extend(goal.locals.keys().cloned());
        reserved.extend(goal.hypotheses.keys().cloned());
        reserved.extend(offered.iter().map(|(_, _, id)| id.to_string()));
        Ok(Selection {
            declarations,
            offered,
            reserved,
        })
    }
}
