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
    pub compare: Option<(&'a str, &'a Expr)>,
}

#[derive(Default)]
struct Symbols {
    heads: BTreeSet<String>,
    sorts: BTreeSet<String>,
    compare_call: bool,
}

impl Symbols {
    fn sort(&mut self, sort: &str, formals: &[String]) {
        sort_heads(sort, formals, &mut |head| {
            self.sorts.insert(head.into());
        });
    }

    fn head(&mut self, name: &str, formals: &[String]) {
        if let Some(range) = name.strip_prefix("$ite.") {
            self.sort(range, formals);
            return;
        }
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

    fn collect(&mut self, expr: &Expr, bound: &mut Vec<String>, formals: &[String], formula: bool) {
        match expr {
            Expr::Name(name) if bound.contains(name) => (),
            Expr::Name(name) => {
                self.head(name, formals);
            }
            Expr::App(f, args) => {
                self.compare_call |= formula && f == "compare" && args.len() == 2;
                self.head(f, formals);
                for arg in args {
                    self.collect(arg, bound, formals, formula);
                }
            }
            Expr::Forall(p, body) => {
                self.sort(&p.sort, formals);
                bound.push(p.name.clone());
                self.collect(body, bound, formals, formula);
                bound.pop();
            }
            Expr::Eq(a, b) | Expr::Imp(a, b) | Expr::Or(a, b) => {
                self.collect(a, bound, formals, formula);
                self.collect(b, bound, formals, formula);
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
                self.collect(term, &mut bound, formals, false);
            }
        }
    }

    fn close(&mut self, decls: &[Decl], goal: &Obligation) {
        let declarations: BTreeMap<_, _> = decls.iter().map(|d| (d.name.as_str(), d)).collect();
        let mut owners = BTreeMap::new();
        for decl in decls {
            if let DeclKind::Data(constructors) = &decl.kind {
                owners.extend(constructors.iter().map(|ctor| (ctor.name.as_str(), decl)));
            }
        }
        let heads = std::mem::take(&mut self.heads);
        for head in &heads {
            let owner = owners.get(head.as_str());
            if let Some(owner) = owner {
                self.sorts.insert(owner.name.clone());
            }
            let formals = owner
                .or_else(|| declarations.get(head.as_str()))
                .map_or(&[][..], |decl| decl.sort_params.as_slice());
            if let Some((domain, range)) = goal.signatures.get(head) {
                for sort in domain.iter().chain([range]) {
                    self.sort(sort, formals);
                }
            }
        }
        self.heads = heads;
        self.close_fields(&declarations);
    }

    fn close_fields(&mut self, declarations: &BTreeMap<&str, &Decl>) {
        let mut pending: Vec<_> = self.sorts.iter().cloned().collect();
        while let Some(sort) = pending.pop() {
            let Some(decl) = declarations.get(sort.as_str()) else {
                continue;
            };
            let DeclKind::Data(constructors) = &decl.kind else {
                continue;
            };
            for ctor in constructors {
                self.heads.insert(ctor.name.clone());
                for field in &ctor.fields {
                    sort_heads(field, &decl.sort_params, &mut |head| {
                        if self.sorts.insert(head.into()) {
                            pending.push(head.into());
                        }
                    });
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

    fn collect_compare<'a>(
        &mut self,
        goal: &'a Obligation,
        ordering_prelude: bool,
    ) -> Result<Option<(&'a str, &'a Expr)>, String> {
        if !ordering_prelude || !self.compare_call {
            return Ok(None);
        }
        let [label] = goal
            .definitions
            .get("compare")
            .map_or(&[][..], Vec::as_slice)
        else {
            return Err("Missing checked compare definition".into());
        };
        let equation = goal
            .globals
            .get(label)
            .ok_or("Missing checked compare equation")?;
        self.collect(equation, &mut vec![], &[], true);
        Ok(Some((label, equation)))
    }
}

fn sort_heads(sort: &str, formals: &[String], take: &mut impl FnMut(&str)) {
    if formals.iter().any(|formal| formal == sort) {
        return;
    }
    if let Some(sort) = Applied::parse(sort) {
        take(sort.head);
        for arg in sort.args {
            sort_heads(arg, formals, take);
        }
    } else {
        take(sort);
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
            if self.ordering_prelude && matches!(name.as_str(), "compare" | "compare_eq") {
                // The checked equation is included automatically at compare calls.
                continue;
            }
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
                symbols.collect(expr, &mut vec![], formals, true);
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
        scrutinee: Option<(&str, &str)>,
    ) -> Result<Selection<'a>, String> {
        let mut symbols = Symbols::default();
        for sort in goal.locals.values() {
            symbols.sort(sort, formals);
        }
        symbols.collect(&goal.goal, &mut vec![], formals, true);
        for (name, formula) in &goal.hypotheses {
            symbols.collect(formula, &mut vec![], formals, true);
            symbols.triggers(doc, &format!("{}/{name}", goal.theorem), formals);
        }
        // The lowered hypothesis can omit a scrutinee that survives in
        // its authored trigger. Pattern replay reconstructs that case
        // constructor at the original applied sort.
        if let Some((name, sort)) = scrutinee
            && symbols.heads.contains(name)
        {
            symbols.sort(sort, formals);
        }
        for (_, _, facts) in &goal.instances {
            for fact in facts {
                symbols.collect(fact, &mut vec![], formals, true);
            }
        }
        for call in &self.plan.calls {
            for fact in &call.facts {
                symbols.collect(fact, &mut vec![], formals, true);
            }
        }
        let offered = self.offers(doc, goal, &mut symbols)?;
        let compare = symbols.collect_compare(goal, self.ordering_prelude)?;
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
            compare,
        })
    }
}
