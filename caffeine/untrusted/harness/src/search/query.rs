//! The wire alphabet is generated, including for names like Bool and λ.
//! Only exact aliases can return as source terms. No worker text is pasted.
mod datatypes;

use super::{Known, Task};
use crate::SExpr;
use caffeine_view::inspection::{
    Atom, Formula, Name, Parameter, Prefix, Spec, Term, Word, bare_calls,
};
use datatypes::Datatypes;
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

/// Terms that a `let` of Z3 gives a name.
type Named<'e, 'a> = BTreeMap<&'e str, Term<'a, Word<'a>>>;

/// The name given to a constant that Z3 made up. No source term has it.
pub(super) const INVENTED: &str = "";

pub(super) struct Names<'a> {
    symbols: BTreeMap<&'a str, String>,
    reverse: BTreeMap<String, &'a str>,
    sorts: BTreeMap<&'a str, String>,
    data: Datatypes<'a>,
}

/// The inputs of a rule or of the goal, each with its type.
type Vars<'a> = BTreeMap<&'a str, (String, &'a str)>;

fn binders<'a>(params: &[Parameter<'a>]) -> Vars<'a> {
    let params = params.iter().enumerate();
    params
        .map(|(i, p)| (p.name, (format!("v{i}"), p.sort.name)))
        .collect()
}

impl<'a> Names<'a> {
    pub fn new(prefix: &Prefix<'a>) -> Self {
        let symbols: BTreeMap<_, _> = prefix
            .symbols()
            .enumerate()
            .map(|(i, (name, _, _))| (name, format!("s{i}")))
            .collect();
        let mut reverse: BTreeMap<_, _> =
            symbols.iter().map(|(&s, wire)| (wire.clone(), s)).collect();
        let data = Datatypes::new(prefix, &mut reverse);
        let sorts = prefix
            .sorts()
            .enumerate()
            .map(|(i, s)| (s, format!("t{i}")))
            .collect();
        Self {
            symbols,
            reverse,
            sorts,
            data,
        }
    }

    fn term<'n, N: Name<'n>>(&self, t: &Term<'n, N>, vars: &Vars) -> String {
        let Some(args) = &t.args else {
            return vars[t.name.text()].0.clone();
        };
        let id = self.symbols.get(t.name.text());
        let id =
            id.unwrap_or_else(|| &self.data.parts[&(self.kind(&args[0], vars), t.name.text())].0);
        if args.is_empty() {
            return id.clone();
        }
        let children: Vec<_> = args.iter().map(|arg| self.term(arg, vars)).collect();
        format!("({id} {})", children.join(" "))
    }

    /// The type of a term. The checker has read it, so it has one.
    fn kind<'t, 'n, N: Name<'n>>(&'t self, t: &Term<'n, N>, vars: &Vars<'t>) -> &'t str {
        match (&t.args, self.data.results.get(t.name.text())) {
            (None, _) => vars[t.name.text()].1,
            (_, Some(sort)) => sort,
            (Some(args), None) => self.data.parts[&(self.kind(&args[0], vars), t.name.text())].1,
        }
    }

    fn atom<'n, N: Name<'n>>(&self, a: &Atom<'n, N>, vars: &Vars) -> String {
        match a {
            Atom::Predicate(t) => self.term(t, vars),
            Atom::Is(value, whole) => {
                let form = &self.symbols[whole.name.text()];
                format!("((_ is {form}) {})", self.term(value, vars))
            }
            Atom::Equal(x, y) => {
                format!("(= {} {})", self.term(x, vars), self.term(y, vars))
            }
        }
    }

    fn formula<'n, N: Name<'n>>(&self, f: &Formula<'n, N>, vars: &Vars) -> String {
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
        let data: BTreeMap<_, _> = prefix.data().collect();
        for sort in prefix.sorts().filter(|sort| !data.contains_key(sort)) {
            let wire = &self.sorts[sort];
            query.smt += &format!("(declare-sort {wire} 0)\n");
            query.display += &format!("sort {sort}\n");
            query.declarations.push(format!("Sort {sort} · {wire}"));
        }
        self.datatypes(&data, query);
        let form = |name| data.values().flatten().any(|form| form.0 == name);
        for (name, inputs, output) in prefix.symbols().filter(|symbol| !form(symbol.0)) {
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
                    .map(|p| format!("({} {})", vars[p.name].0, self.sorts[p.sort.name]))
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
        q.smt += "; caffeine-close\n; rlimit 200000\n";
        self.signature(prefix, &mut q);
        q.display += "\n";
        self.rules(prefix, &mut q);
        let vars = binders(&target.params);
        for p in &target.params {
            let wire = &vars[p.name].0;
            q.smt += &format!("(declare-const {wire} {})\n", self.sorts[p.sort.name]);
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
            "    // Z3 tests the denial of {}\n    done\n}}\n",
            task.goal
        );
        q.assert(
            format!("(not {})", self.formula(task.goal, &vars)),
            format!("Denied goal of {} · {}", target.name, task.goal),
            &task.goal_span,
        );
        q.finish(page)
    }

    fn decode<'e>(
        &self,
        prefix: &Prefix<'a>,
        expr: &SExpr<'e>,
        named: &Named<'e, 'a>,
        depth: usize,
    ) -> Option<Term<'a, Word<'a>>> {
        if depth >= 40 {
            return None;
        }
        let (id, args) = match expr {
            SExpr::Atom(id) if named.contains_key(id) => return named.get(id).cloned(),
            SExpr::Atom(id) if id.starts_with('v') => {
                let name = prefix.target.params.get(index(id, 'v')?)?.name;
                return Some(Term {
                    name: name.into(),
                    args: None,
                    short: None,
                });
            }
            SExpr::Atom(id) => (*id, vec![]),
            SExpr::List(list) => {
                if let Some((named, body)) = self.opened(prefix, list, named, depth) {
                    return self.decode(prefix, body, &named, depth + 1);
                }
                let (head, tail) = list.split_first()?;
                if tail.is_empty() {
                    return None;
                }
                let args = tail
                    .iter()
                    .map(|e| self.decode(prefix, e, named, depth + 1))
                    .collect::<Option<_>>()?;
                (head.atom()?, args)
            }
        };
        match self.reverse.get(id) {
            Some(name) => Some(Term::call((*name).into(), args)),
            None => id.contains('!').then_some(Term {
                name: INVENTED.into(),
                args: None,
                short: None,
            }),
        }
    }

    /// `(let ((a!1 t)) body)`, as Z3 prints a deep term.
    fn opened<'e, 'x>(
        &self,
        prefix: &Prefix<'a>,
        list: &'x [SExpr<'e>],
        named: &Named<'e, 'a>,
        depth: usize,
    ) -> Option<(Named<'e, 'a>, &'x SExpr<'e>)> {
        let [SExpr::Atom("let"), SExpr::List(pairs), body] = list else {
            return None;
        };
        let mut inner = named.clone();
        for pair in pairs {
            let SExpr::List(pair) = pair else {
                return None;
            };
            let [SExpr::Atom(name), value] = &pair[..] else {
                return None;
            };
            inner.insert(name, self.decode(prefix, value, named, depth + 1)?);
        }
        Some((inner, body))
    }

    /// The name of a request and its arguments, as Z3 has them. There may be
    /// constants of its own among them.
    pub fn called(
        &self,
        prefix: &Prefix<'a>,
        event: &str,
    ) -> Option<(String, Vec<Term<'a, Word<'a>>>)> {
        let expr = SExpr::parse(event.split_once(' ')?.1).ok()?;
        let mut expr = &expr;
        let mut named = Named::new();
        while let SExpr::List(list) = expr
            && let Some((inner, body)) = self.opened(prefix, list, &named, 0)
        {
            (named, expr) = (inner, body);
        }
        let (id, args) = match expr {
            SExpr::Atom(id) => (*id, &[][..]),
            SExpr::List(list) => {
                let (id, args) = list.split_first()?;
                (id.atom()?, args)
            }
        };
        let args = args.iter().map(|e| self.decode(prefix, e, &named, 0));
        Some((id.to_owned(), args.collect::<Option<_>>()?))
    }

    /// The rule and the arguments of an event. Z3 may have fewer arguments
    /// than the rule.
    pub fn request(
        &self,
        prefix: &Prefix<'a>,
        event: &str,
    ) -> Option<(usize, Vec<Term<'a, Word<'a>>>)> {
        let (id, args) = self.called(prefix, event)?;
        let rule = index(&id, 'r')?;
        (!prefix.rules.get(rule)?.params.is_empty()).then_some((rule, args))
    }

    /// The same for display: only what is an instance as it stands.
    pub fn binding(
        &self,
        prefix: &Prefix<'a>,
        event: &str,
    ) -> Option<(usize, Vec<Term<'a, Word<'a>>>)> {
        fn invented(t: &Term<Word>) -> bool {
            t.name.text() == INVENTED || t.args.iter().flatten().any(invented)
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
