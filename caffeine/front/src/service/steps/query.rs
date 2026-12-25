//! The wire alphabet is generated, including for names like Bool and λ.
//! Only exact aliases can return as source terms. No worker text is pasted.
use super::{Known, Task};
use caffeine_discovery::SExpr;
use caffeine_steps::inspection::{Atom, Formula, Parameter, Prefix, Spec, Term, bare_calls};
use serde_json::{Value, json};
use std::{collections::BTreeMap, ops::Range};

// Record the source range at the only point that emits an assertion.
// Neither the order of rules nor the spelling of a fact identifies a row.
#[derive(Default)]
struct Query {
    smt: String,
    display: String,
    origins: Vec<String>,
    spans: Vec<Range<usize>>,
    declarations: Vec<String>,
}

impl Query {
    fn assert(&mut self, body: String, why: String, span: &Range<usize>) {
        self.smt += &format!("(assert {body})\n");
        self.origins.push(why);
        self.spans.push(span.clone());
    }

    fn statement(&mut self, spec: &Spec) {
        let args = spec
            .params
            .iter()
            .map(|p| format!("{}: {}", p.name, p.sort))
            .collect::<Vec<_>>()
            .join(", ");
        let head = declaration_head(spec.name, &args);
        self.display += &format!("spec {head} {{ {} }}\n", spec.statement);
    }

    fn finish(self, page: &mut Value) -> String {
        page["query"] = json!(self.display);
        page["origins"] = json!(self.origins);
        page["origin_spans"] = json!(self.spans);
        page["declaration_origins"] = json!(self.declarations);
        page["smt"] = json!(self.smt);
        self.smt
    }
}

fn declaration_head(name: &str, params: &str) -> String {
    if params.is_empty() {
        name.into()
    } else {
        format!("{name}({params})")
    }
}

/// The name given to a constant that Z3 made up. No source term has it.
pub(super) const INVENTED: &str = "";

pub(super) struct Names<'a> {
    symbols: BTreeMap<&'a str, String>,
    reverse: BTreeMap<String, &'a str>,
    sorts: BTreeMap<&'a str, String>,
}

fn binders<'a>(params: &[Parameter<'a>]) -> BTreeMap<&'a str, String> {
    params
        .iter()
        .enumerate()
        .map(|(i, p)| (p.name, format!("v{i}")))
        .collect()
}

impl<'a> Names<'a> {
    pub fn new(prefix: &Prefix<'a>) -> Self {
        let symbols: BTreeMap<_, _> = prefix
            .symbols()
            .enumerate()
            .map(|(i, (name, _, _))| (name, format!("s{i}")))
            .collect();
        let reverse = symbols.iter().map(|(&s, wire)| (wire.clone(), s)).collect();
        let sorts = prefix
            .sorts()
            .enumerate()
            .map(|(i, s)| (s, format!("t{i}")))
            .collect();
        Self {
            symbols,
            reverse,
            sorts,
        }
    }

    fn term(&self, t: &Term, vars: &BTreeMap<&str, String>) -> String {
        let Some(args) = &t.args else {
            return vars[t.name].clone();
        };
        let id = &self.symbols[t.name];
        if args.is_empty() {
            return id.clone();
        }
        let children: Vec<_> = args.iter().map(|arg| self.term(arg, vars)).collect();
        format!("({id} {})", children.join(" "))
    }

    fn atom(&self, a: &Atom, vars: &BTreeMap<&str, String>) -> String {
        match a {
            Atom::Predicate(t) => self.term(t, vars),
            Atom::Equal(x, y) => format!("(= {} {})", self.term(x, vars), self.term(y, vars)),
        }
    }

    fn formula(&self, f: &Formula, vars: &BTreeMap<&str, String>) -> String {
        match f {
            Formula::Atomic(a) => self.atom(a, vars),
            Formula::False => "false".into(),
            Formula::Not(body) => format!("(not {})", self.formula(body, vars)),
            Formula::And(parts) | Formula::Or(parts) => {
                let op = if matches!(f, Formula::And(_)) {
                    "and"
                } else {
                    "or"
                };
                let args = parts
                    .iter()
                    .map(|p| self.formula(p, vars))
                    .collect::<Vec<_>>();
                format!("({op} {})", args.join(" "))
            }
            Formula::Implies(h, tail) => {
                format!(
                    "(=> {} {})",
                    self.formula(h, vars),
                    self.formula(tail, vars)
                )
            }
            // R-STEPS-17. [SMTLIBCore27] equality on Bool.
            Formula::Iff(left, right) => {
                format!(
                    "(= {} {})",
                    self.formula(left, vars),
                    self.formula(right, vars)
                )
            }
        }
    }

    fn signature(&self, prefix: &Prefix, query: &mut Query) {
        for sort in prefix.sorts() {
            let wire = &self.sorts[sort];
            query.smt += &format!("(declare-sort {wire} 0)\n");
            query.display += &format!("sort {sort}\n");
            query.declarations.push(format!("Sort {sort} · {wire}"));
        }
        for (name, inputs, output) in prefix.symbols() {
            let args: Vec<_> = inputs.iter().map(|s| self.sorts[s].as_str()).collect();
            let result = output.map_or("Bool", |s| &self.sorts[s]);
            let id = &self.symbols[name];
            query.smt += &format!("(declare-fun {id} ({}) {result})\n", args.join(" "));
            let signature = declaration_head(name, &inputs.join(", "));
            query.display += &match output {
                Some(sort) => format!("function {signature} -> {sort}\n"),
                None => format!("predicate {signature}\n"),
            };
            query
                .declarations
                .push(format!("Signature of {name} · {id}"));
        }
    }

    fn rules(&self, prefix: &Prefix, query: &mut Query) {
        for (i, rule) in prefix.rules.iter().enumerate() {
            let vars = binders(&rule.params);
            let mut body = self.formula(&rule.statement, &vars);
            if !vars.is_empty() {
                let decls: Vec<_> = rule
                    .params
                    .iter()
                    .map(|p| format!("({} {})", vars[p.name], self.sorts[p.sort]))
                    .collect();
                body = format!("(forall ({}) (! {body} :qid r{i}))", decls.join(" "));
            }
            let kind = if prefix.postulates.contains(rule.name) {
                query.display += "postulate ";
                "Postulate"
            } else {
                query.display += "// Proved earlier\n";
                "Proved spec"
            };
            query.statement(rule);
            query.assert(body, format!("{kind} {}", rule.name), &rule.statement_span);
        }
    }

    pub fn script(&self, task: &Task, page: &mut Value) -> String {
        let prefix = task.scope;
        let target = &prefix.target;
        let mut q = Query::default();
        q.smt += "; caffeine-close\n; rlimit 1000000\n";
        self.signature(prefix, &mut q);
        q.display += "\n";
        self.rules(prefix, &mut q);
        let vars = binders(&target.params);
        for p in &target.params {
            let wire = &vars[p.name];
            q.smt += &format!("(declare-const {wire} {})\n", self.sorts[p.sort]);
            q.declarations
                .push(format!("Parameter {} of sort {} · {wire}", p.name, p.sort));
        }
        q.display += "\n";
        q.statement(target);
        q.display += &format!("proof {} {{\n", target.name);
        if let Some(h) = task.opening {
            q.display += &format!("    assume {h} // From the outer condition\n");
            q.assert(
                self.formula(h, &vars),
                format!("Outer condition of {}", target.name),
                &target.head_span,
            );
        }
        let mut shown: Option<&Range<usize>> = None;
        for Known {
            formula,
            span,
            origin,
            written,
        } in task.facts
        {
            if !written {
                q.display += &format!("    // {origin}: {formula}\n");
            } else if shown != Some(span) {
                let line = bare_calls(&task.source[span.clone()]);
                q.display += &format!("    {line}\n");
                shown = Some(span);
            }
            q.assert(
                self.formula(formula, &vars),
                format!("{origin} · {formula}"),
                span,
            );
        }
        q.display += &format!(
            "    // Z3 tests the denial of {}\n    close\n}}\n",
            task.goal
        );
        q.assert(
            format!("(not {})", self.formula(task.goal, &vars)),
            format!("Denied goal of {} · {}", target.name, task.goal),
            &task.goal_span,
        );
        q.finish(page)
    }

    fn decode(&self, prefix: &Prefix<'a>, expr: &SExpr, depth: usize) -> Option<Term<'a>> {
        if depth >= 40 {
            return None;
        }
        let (id, args) = match expr {
            SExpr::Atom(id) if id.starts_with('v') => {
                let name = prefix.target.params.get(index(id, 'v')?)?.name;
                return Some(Term { name, args: None });
            }
            SExpr::Atom(id) => (*id, vec![]),
            SExpr::List(list) => {
                let (head, tail) = list.split_first()?;
                if tail.is_empty() {
                    return None;
                }
                let args = tail
                    .iter()
                    .map(|e| self.decode(prefix, e, depth + 1))
                    .collect::<Option<_>>()?;
                (head.atom()?, args)
            }
        };
        match self.reverse.get(id) {
            Some(name) => Some(Term {
                name,
                args: Some(args),
            }),
            None => id.contains('!').then_some(Term {
                name: INVENTED,
                args: None,
            }),
        }
    }

    /// The rule and the arguments of an event, as Z3 has them. It may have
    /// fewer arguments than the rule, and constants of its own.
    pub fn request(&self, prefix: &Prefix<'a>, event: &str) -> Option<(usize, Vec<Term<'a>>)> {
        let expr = SExpr::parse(event.split_once(' ')?.1).ok()?;
        let (id, args) = match &expr {
            SExpr::Atom(id) => (*id, &[][..]),
            SExpr::List(list) => {
                let (id, args) = list.split_first()?;
                (id.atom()?, args)
            }
        };
        let rule = index(id, 'r')?;
        if prefix.rules.get(rule)?.params.is_empty() {
            return None;
        }
        let args = args.iter().map(|e| self.decode(prefix, e, 0));
        Some((rule, args.collect::<Option<_>>()?))
    }

    /// The same for display: only what is an instance as it stands.
    pub fn binding(&self, prefix: &Prefix<'a>, event: &str) -> Option<(usize, Vec<Term<'a>>)> {
        fn invented(t: &Term) -> bool {
            t.name == INVENTED || t.args.iter().flatten().any(invented)
        }
        let (rule, args) = self.request(prefix, event)?;
        let whole = args.len() == prefix.rules[rule].params.len();
        (whole && !args.iter().any(invented)).then_some((rule, args))
    }
}

fn index(word: &str, prefix: char) -> Option<usize> {
    let i = word.strip_prefix(prefix)?.parse::<usize>().ok()?;
    (word == format!("{prefix}{i}")).then_some(i)
}
