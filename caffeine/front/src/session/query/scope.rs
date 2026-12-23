//! Compute the signature from the formulas actually sent to the worker.
//! In particular a declaration's mere presence must not affect binder names.
use super::{BTreeSet, Decl, DeclKind, Expr, Obligation, Query};
use crate::parser::Document;
use caffeine_kernel::syntax::{Applied, Pos};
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
    fn sort(&mut self, sort: &str, formals: &[String]) {
        if formals.iter().any(|formal| formal == sort) {
            return;
        }
        if let Some(sort) = Applied::parse(sort) {
            self.sorts.insert(sort.head.into());
            for arg in sort.args {
                self.sort(arg, formals);
            }
        } else {
            self.sorts.insert(sort.into());
        }
    }

    fn head(&mut self, name: &str, formals: &[String]) {
        if name.contains('[')
            && let Some(applied) = Applied::parse(name)
        {
            self.heads.insert(applied.head.into());
            for arg in applied.args {
                self.sort(arg, formals);
            }
        } else {
            self.heads.insert(name.into());
        }
    }

    fn collect(&mut self, expr: &Expr, bound: &mut Vec<String>, formals: &[String]) {
        match expr {
            Expr::Name(name) if bound.contains(name) => (),
            Expr::Name(name) => {
                self.head(name, formals);
            }
            Expr::App(f, args) => {
                self.head(f, formals);
                for arg in args {
                    self.collect(arg, bound, formals);
                }
            }
            Expr::Forall(p, body) => {
                self.sort(&p.sort, formals);
                bound.push(p.name.clone());
                self.collect(body, bound, formals);
                bound.pop();
            }
            Expr::Eq(a, b) | Expr::Imp(a, b) | Expr::Or(a, b) => {
                self.collect(a, bound, formals);
                self.collect(b, bound, formals);
            }
            Expr::False => (),
        }
    }

    fn triggers(&mut self, doc: &Document, id: &str, formals: &[String]) {
        if let Some(groups) = doc.triggers.get(id) {
            let mut bound = doc
                .trigger_binders
                .get(id)
                .into_iter()
                .flatten()
                .map(|p| p.name.clone())
                .collect();
            for term in groups.iter().flatten() {
                self.collect(term, &mut bound, formals);
            }
        }
    }

    fn close(&mut self, decls: &[Decl], goal: &Obligation) {
        let schemes: BTreeMap<_, _> = decls
            .iter()
            .filter(|d| !d.sort_params.is_empty())
            .map(|d| (d.name.as_str(), d.sort_params.as_slice()))
            .collect();
        let heads = std::mem::take(&mut self.heads);
        for head in &heads {
            let formals = schemes.get(head.as_str()).copied().unwrap_or_default();
            if let Some((domain, range)) = goal.signatures.get(head) {
                for sort in domain.iter().chain([range]) {
                    self.sort(sort, formals);
                }
            }
        }
        self.heads = heads;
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
        let slot = doc.slots.iter().find(|slot| slot.matches(goal));
        for (pos, name) in slot.into_iter().flat_map(|s| &s.allows) {
            if self.plan.targets.contains(name) {
                self.warnings.push(format!(
                    "Line {} offers a recursive spec. Only structurally decreasing instances of {name} are eligible.",
                    pos.line
                ));
                continue;
            }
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
                let formals = doc
                    .decls
                    .iter()
                    .find(|d| d.name == *id)
                    .map_or(&[][..], |d| d.sort_params.as_slice());
                symbols.collect(expr, &mut vec![], formals);
                symbols.triggers(doc, id, formals);
            }
            self.allowed.insert(name.clone(), ids.to_vec());
        }
        Ok(offered)
    }

    pub(super) fn select<'a>(
        &mut self,
        doc: &'a Document,
        goal: &'a Obligation,
        formals: &[String],
    ) -> Result<Selection<'a>, String> {
        let mut symbols = Symbols::default();
        for sort in goal.locals.values() {
            symbols.sort(sort, formals);
        }
        symbols.collect(&goal.goal, &mut vec![], formals);
        for (name, formula) in &goal.hypotheses {
            symbols.collect(formula, &mut vec![], formals);
            symbols.triggers(doc, &format!("{}/{name}", goal.theorem), formals);
        }
        for (_, _, facts) in &goal.instances {
            for fact in facts {
                symbols.collect(fact, &mut vec![], formals);
            }
        }
        for call in &self.plan.calls {
            for fact in &call.facts {
                symbols.collect(fact, &mut vec![], formals);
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
        let mut reserved = symbols.heads;
        reserved.extend(symbols.sorts);
        reserved.extend(formals.iter().cloned());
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
