use super::encode::{Formula, binders, symbol};
use caffeine_front::v1::Document;
use caffeine_kernel::{
    Obligation,
    syntax::{Decl, DeclKind, Expr, Param, ProofKind},
};
use std::collections::BTreeSet;

#[derive(Default)]
pub struct Query {
    pub order: super::hints::Order,
    pub script: String,
    pub declarations: String,
    pub warnings: Vec<String>,
    definitions: BTreeSet<String>,
    reserved: BTreeSet<String>,
}

impl Query {
    pub fn unavailable(error: String) -> Self {
        Self {
            warnings: vec![error],
            ..Self::default()
        }
    }
    fn signature(&mut self, f: &str, args: &[String], out: &str) {
        let domain = args.iter().map(|a| symbol(a)).collect::<Vec<_>>().join(" ");
        let rank = if args.is_empty() {
            format!("constant {f}: {out}")
        } else if out == "Bool" {
            format!("predicate {f}({})", args.join(", "))
        } else {
            format!("function {f}({}) -> {out}", args.join(", "))
        };
        self.declarations.push_str(&format!("{rank}\n"));
        self.script.push_str(&format!(
            "(declare-fun {} ({domain}) {})\n",
            symbol(f),
            symbol(out)
        ));
    }

    fn declare(&mut self, d: &Decl, goal: &Obligation) {
        let name = &d.name;
        if name == "Int" || name.starts_with('$') {
            return;
        }
        match &d.kind {
            DeclKind::Sort | DeclKind::Data(_) => {
                self.script
                    .push_str(&format!("(declare-sort {} 0)\n", symbol(name)));
                self.declarations.push_str(&format!("sort {name}\n"));
                if let DeclKind::Data(ctors) = &d.kind {
                    self.warnings.push(format!("Z3 sees {name} as an uninterpreted sort and its constructors as functions (CF-001)."));
                    for c in ctors {
                        self.signature(&c.name, &c.fields, name);
                    }
                }
            }
            DeclKind::Function(..) | DeclKind::Def(..) => {
                let (args, out) = &goal.signatures[name];
                self.signature(name, args, out);
                if matches!(d.kind, DeclKind::Def(..)) {
                    self.definitions.insert(name.clone());
                }
            }
            _ => {}
        }
    }

    fn assert(&mut self, name: &str, src: &[Param], patterns: &[Vec<Expr>], expr: &Expr) {
        let sender = Formula {
            reserved: &self.reserved,
            order: Default::default(),
            label: name,
            source: src,
            patterns,
        };
        let formula = sender.encode(expr);
        if !name.is_empty() {
            self.order.insert(name.into(), sender.order.into_inner());
        }
        self.script.push_str(&format!("(assert {formula})\n"));
    }

    fn locals(&mut self, goal: &Obligation, order: Vec<&str>) {
        let mut seen = BTreeSet::new();
        for n in order
            .into_iter()
            .chain(goal.locals.keys().map(String::as_str))
        {
            if let Some(sort) = goal.locals.get(n)
                && seen.insert(n)
            {
                self.script
                    .push_str(&format!("(declare-const {} {})\n", symbol(n), symbol(sort)));
                self.declarations
                    .push_str(&format!("constant {n}: {sort}\n"));
            }
        }
    }

    fn declarations(&mut self, prefix: &[Decl], goal: &Obligation) -> Result<(), String> {
        for decl in prefix {
            if matches!(decl.kind, DeclKind::Data(_) | DeclKind::Sort)
                && matches!(
                    decl.name.as_str(),
                    "Real"
                        | "String"
                        | "Array"
                        | "Seq"
                        | "RegEx"
                        | "BitVec"
                        | "FloatingPoint"
                        | "RoundingMode"
                )
            {
                return Err(format!(
                    "Sort '{}' conflicts with a built-in Z3 sort. Rename it for discovery.",
                    decl.name
                ));
            }
            self.declare(decl, goal);
        }
        Ok(())
    }

    fn hypotheses(
        &mut self,
        doc: &Document,
        goal: &Obligation,
        prefix: &[Decl],
        requires: &[(String, Expr)],
        labels: Vec<&String>,
        arm: Option<(&str, &caffeine_kernel::syntax::Case)>,
    ) -> Result<(), String> {
        let mut seen = BTreeSet::new();
        for n in labels.into_iter().chain(goal.hypotheses.keys()) {
            if let Some(expr) = goal.hypotheses.get(n)
                && seen.insert(n)
            {
                let mut source = requires
                    .iter()
                    .find(|(k, _)| k == n)
                    .map(|(_, e)| binders(prefix, e))
                    .unwrap_or_else(|| {
                        requires
                            .iter()
                            .flat_map(|(_, e)| binders(prefix, e))
                            .collect()
                    });
                let key = format!("{}/{n}", goal.theorem);
                let patterns = doc.triggers.get(&key).map_or(&[][..], Vec::as_slice);
                // Substituting a quantified Bool argument can introduce or
                // duplicate binders. Never shift a later name onto that prefix.
                if patterns.is_empty() && source.len() != binders(&[], expr).len() {
                    source.clear();
                }
                let patterns = super::pattern::prepare(patterns, &source, goal, arm)?;
                let label = if n.starts_with('$') { "" } else { n };
                self.assert(label, &source, &patterns, expr);
            }
        }
        Ok(())
    }

    fn globals(
        &mut self,
        doc: &Document,
        goal: &Obligation,
        prefix: &[Decl],
    ) -> Result<(), String> {
        for d in prefix {
            if let Some(expr) = goal.globals.get(&d.name) {
                let src = match &d.kind {
                    DeclKind::Axiom(ps, _) | DeclKind::Theorem { params: ps, .. } => ps,
                    _ => continue,
                };
                let patterns = doc.triggers.get(&d.name).map_or(&[][..], Vec::as_slice);
                let patterns = super::pattern::prepare(patterns, src, goal, None)?;
                self.assert(&d.name, src, &patterns, expr);
            }
        }
        Ok(())
    }
}

pub fn lower(doc: &Document, goal: &Obligation, limit: u32) -> Result<Query, String> {
    let mut q = Query {
        reserved: goal.reserved.clone(),
        script: format!("; caffeine-close\n; rlimit {limit}\n"),
        ..Query::default()
    };
    let (idx, d) = doc
        .decls
        .iter()
        .enumerate()
        .find(|(_, d)| d.name == goal.theorem)
        .ok_or("missing theorem")?;
    let prefix = &doc.decls[..idx];
    let DeclKind::Theorem {
        params,
        requires,
        proof,
        ..
    } = &d.kind
    else {
        return Err("expected theorem".into());
    };
    let mut order: Vec<_> = params.iter().map(|p| p.name.as_str()).collect();
    let mut labels: Vec<_> = requires.iter().map(|(n, _)| n).collect();
    let mut arm = None;
    if let ProofKind::Induction { var, cases, .. } = &proof.kind
        && let Some(case) = cases
            .iter()
            .find(|c| Some(&c.constructor) == goal.case.as_ref())
    {
        arm = Some((var.as_str(), case));
        order.extend(case.fields.iter().map(String::as_str));
        labels.extend(&case.hypotheses);
    }
    q.declarations(prefix, goal)?;
    q.locals(goal, order);
    q.globals(doc, goal, prefix)?;
    q.hypotheses(doc, goal, prefix, requires, labels, arm)?;
    let neg = Expr::Imp(Box::new(goal.goal.clone()), Box::new(Expr::False));
    q.assert("", &[], &[], &neg);
    if q.definitions
        .iter()
        .any(|n| q.script.contains(&format!("({} ", symbol(n))))
    {
        q.warnings
            .push("Unexpanded definition calls are uninterpreted in Z3 (CF-002).".into());
    }
    Ok(q)
}
