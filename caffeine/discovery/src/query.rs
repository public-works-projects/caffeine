use crate::z3text;
use caffeine_kernel::{
    Obligation,
    syntax::{Expr, Hint, Param},
};
use std::collections::{BTreeMap, BTreeSet};

pub struct Query {
    pub script: String,
    pub display: String,
}

fn symbol(name: &str) -> String {
    let mut out = String::from("cf_");
    for c in name.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            out.push(c);
        } else {
            out.push_str(&format!("${:X}$", c as u32));
        }
    }
    out
}

fn sort(s: &str) -> String {
    if s == "Bool" { s.to_owned() } else { symbol(s) }
}

fn form(e: &Expr) -> String {
    use Expr::*;
    match e {
        Name(s) => symbol(s),
        App(s, args) if args.is_empty() => symbol(s),
        App(s, args) => format!(
            "({} {})",
            symbol(s),
            args.iter().map(form).collect::<Vec<_>>().join(" ")
        ),
        Eq(a, b) => format!("(= {} {})", form(a), form(b)),
        Imp(a, b) => format!("(=> {} {})", form(a), form(b)),
        Or(a, b) => format!("(or {} {})", form(a), form(b)),
        Forall(..) => quantified(e, None, None),
        False => "false".into(),
    }
}

fn binders(mut expr: &Expr) -> (Vec<&Param>, &Expr) {
    let mut params = vec![];
    while let Expr::Forall(p, body) = expr {
        params.push(p);
        expr = body;
    }
    (params, expr)
}

fn quantified(e: &Expr, name: Option<&str>, pattern: Option<&str>) -> String {
    let (params, body) = binders(e);
    if params.is_empty() {
        return form(body);
    }
    let declarations = params
        .iter()
        .map(|p| format!("({} {})", symbol(&p.name), sort(&p.sort)))
        .collect::<Vec<_>>()
        .join(" ");
    let mut inner = form(body);
    if let Some(id) = name {
        let annotation = pattern
            .map(|p| format!(" :pattern ({p})"))
            .unwrap_or_default();
        inner = format!("(! {inner} :qid {}{annotation})", symbol(id));
    }
    format!("(forall ({declarations}) {inner})")
}

fn pattern_term<'a>(
    term: &Expr,
    goal: &'a Obligation,
    names: &BTreeMap<&str, &'a Param>,
    used: &mut BTreeSet<String>,
) -> Result<(String, &'a str), String> {
    match term {
        Expr::Name(n) if names.contains_key(n.as_str()) => {
            used.insert(n.clone());
            let p = names[n.as_str()];
            Ok((symbol(&p.name), &p.sort))
        }
        Expr::Name(n)
            if goal
                .signatures
                .get(n)
                .is_some_and(|(args, _)| args.is_empty()) =>
        {
            Ok((symbol(n), &goal.signatures[n].1))
        }
        Expr::App(f, args) => {
            let (inputs, output) = goal
                .signatures
                .get(f)
                .ok_or_else(|| format!("unknown trigger function '{f}'"))?;
            if args.len() != inputs.len() || args.is_empty() {
                return Err(format!("invalid trigger arity for '{f}'"));
            }
            let mut text = format!("({}", symbol(f));
            for (arg, expected) in args.iter().zip(inputs) {
                let (t, found) = pattern_term(arg, goal, names, used)?;
                if found != expected {
                    return Err(format!("trigger '{f}' expects {expected}, found {found}"));
                }
                text.push(' ');
                text.push_str(&t);
            }
            Ok((text + ")", output))
        }
        _ => Err("a trigger must use declared functions and bound parameters".into()),
    }
}

fn hints(goal: &mut Obligation, options: &[Hint]) -> Result<BTreeMap<String, String>, String> {
    let mut selected = BTreeSet::new();
    let mut patterns = BTreeMap::new();
    for h in options {
        match h {
            Hint::Use(name) => {
                if !goal.globals.contains_key(name) {
                    return Err(format!("unknown global premise '{name}' in use hint"));
                }
                selected.insert(name.clone());
            }
            Hint::Trigger {
                lemma,
                params,
                pattern,
            } => {
                let fact = goal
                    .globals
                    .get(lemma)
                    .ok_or_else(|| format!("unknown trigger target '{lemma}'"))?;
                let (actual, _) = binders(fact);
                let map: BTreeMap<_, _> = params
                    .iter()
                    .map(String::as_str)
                    .zip(actual.iter().copied())
                    .collect();
                if actual.len() != params.len() || map.len() != params.len() || actual.is_empty() {
                    return Err(format!(
                        "trigger '{lemma}' needs {} distinct binders",
                        actual.len()
                    ));
                }
                let mut used = BTreeSet::new();
                let (text, _) = pattern_term(pattern, goal, &map, &mut used)?;
                if !matches!(pattern, Expr::App(..)) || used.len() != params.len() {
                    return Err(format!(
                        "trigger for '{lemma}' must apply a function and cover every binder"
                    ));
                }
                if patterns.insert(lemma.clone(), text).is_some() {
                    return Err(format!("duplicate trigger on '{lemma}'"));
                }
            }
        }
    }
    if !selected.is_empty() {
        goal.globals.retain(|n, _| selected.contains(n));
        if let Some(l) = patterns.keys().find(|k| !selected.contains(*k)) {
            return Err(format!("trigger for '{l}' excluded by use hints"));
        }
    }
    Ok(patterns)
}

fn bound_sorts<'a>(expr: &'a Expr, sorts: &mut BTreeSet<&'a String>) {
    use Expr::*;
    match expr {
        Forall(p, e) => {
            sorts.insert(&p.sort);
            bound_sorts(e, sorts);
        }
        Eq(a, b) | Imp(a, b) | Or(a, b) => {
            bound_sorts(a, sorts);
            bound_sorts(b, sorts);
        }
        App(_, args) => {
            for arg in args {
                bound_sorts(arg, sorts);
            }
        }
        _ => {}
    }
}

// Use uninterpreted functions for irreducible terms. Only equations already
// reduced by the kernel participate. A satisfiable abstraction is inconclusive.
pub fn lower(goal: &mut Obligation, options: &[Hint], rlimit: u32) -> Result<Query, String> {
    let patterns = hints(goal, options)?;
    let mut script = format!(
        "(set-option :rlimit {rlimit})\n(set-option :auto-config false)\n(set-option :smt.threads 1)\n(set-option :smt.random_seed 0)\n"
    );
    let mut display =
        format!("classic SMT, resource limit {rlimit}, seed 0, one thread, auto-config false\n");
    let mut sorts = BTreeSet::new();
    sorts.extend(goal.locals.values());
    for (args, out) in goal.signatures.values() {
        sorts.extend(args);
        sorts.insert(out);
    }
    for e in goal
        .globals
        .values()
        .chain(goal.hypotheses.values())
        .chain([&goal.goal])
    {
        bound_sorts(e, &mut sorts);
    }
    for s in sorts {
        if s != "Bool" {
            script.push_str(&format!("(declare-sort {} 0)\n", sort(s)));
            display.push_str(&format!("sort {s}\n"));
        }
    }
    for (n, (args, out)) in &goal.signatures {
        let formal = args.iter().map(|s| sort(s)).collect::<Vec<_>>().join(" ");
        script.push_str(&format!(
            "(declare-fun {} ({formal}) {})\n",
            symbol(n),
            sort(out)
        ));
        display.push_str(&format!("function {n}({}) -> {out}\n", args.join(", ")));
    }
    for (n, s) in &goal.locals {
        script.push_str(&format!("(declare-const {} {})\n", symbol(n), sort(s)));
        display.push_str(&format!("constant {n} : {s}\n"));
    }
    for (n, f) in goal.globals.iter().chain(&goal.hypotheses) {
        let formula = quantified(f, Some(n), patterns.get(n).map(String::as_str));
        script.push_str(&format!("(assert {formula})\n"));
        display.push_str(&format!("assert {n} = {}\n", z3text::render(&formula)?));
    }
    let negated = format!("(not {})", form(&goal.goal));
    display.push_str(&format!(
        "assert negated_goal = {}\n",
        z3text::render(&negated)?
    ));
    script.push_str(&format!("(assert {negated})\n(check-sat-using smt)\n(get-info :reason-unknown)\n(get-info :all-statistics)\n"));
    Ok(Query { script, display })
}
