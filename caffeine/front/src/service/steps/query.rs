//! The wire alphabet is generated, including for names like Bool and λ.
//! Only exact aliases can return as source terms. No worker text is pasted.
use super::Task;
use caffeine_discovery::SExpr;
use caffeine_steps::inspection::{Atom, Formula, Parameter, Prefix, Term};
use std::collections::BTreeMap;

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
            Formula::Implies(h, tail) => {
                format!("(=> {} {})", self.atom(h, vars), self.formula(tail, vars))
            }
        }
    }

    pub fn script(&self, task: &Task) -> String {
        let prefix = task.scope;
        let mut out = String::from("; caffeine-close\n; rlimit 1000000\n");
        for sort in self.sorts.values() {
            out += &format!("(declare-sort {sort} 0)\n");
        }
        for (name, inputs, output) in prefix.symbols() {
            let args: Vec<_> = inputs.iter().map(|s| self.sorts[s].as_str()).collect();
            let result = output.map_or("Bool", |s| &self.sorts[s]);
            out += &format!(
                "(declare-fun {} ({}) {result})\n",
                self.symbols[name],
                args.join(" ")
            );
        }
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
            out += &format!("(assert {body})\n");
        }
        let vars = binders(&prefix.target.params);
        for p in &prefix.target.params {
            out += &format!("(declare-const {} {})\n", vars[p.name], self.sorts[p.sort]);
        }
        if let Some(h) = task.opening {
            out += &format!("(assert {})\n", self.atom(h, &vars));
        }
        for fact in task.facts {
            out += &format!("(assert {})\n", self.formula(fact, &vars));
        }
        out + &format!("(assert (not {}))\n", self.formula(task.goal, &vars))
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
        Some(Term {
            name: self.reverse.get(id)?,
            args: Some(args),
        })
    }

    pub fn binding(&self, prefix: &Prefix<'a>, event: &str) -> Option<(usize, Vec<Term<'a>>)> {
        let expr = SExpr::parse(event.split_once(' ')?.1).ok()?;
        let (id, args) = expr.list()?.split_first()?;
        let rule = index(id.atom()?, 'r')?;
        if args.is_empty() || prefix.rules.get(rule)?.params.len() != args.len() {
            return None;
        }
        Some((
            rule,
            args.iter()
                .map(|e| self.decode(prefix, e, 0))
                .collect::<Option<_>>()?,
        ))
    }
}

fn index(word: &str, prefix: char) -> Option<usize> {
    let i = word.strip_prefix(prefix)?.parse::<usize>().ok()?;
    (word == format!("{prefix}{i}")).then_some(i)
}
