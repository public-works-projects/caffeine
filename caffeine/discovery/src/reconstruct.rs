//! Bounded proof search over normalized kernel obligations.
//!
//! Solver bindings influence search order. Every proposed deduction is source
//! text and still has to pass parsing and independent replay.
use caffeine_kernel::Obligation;
use caffeine_kernel::syntax::{Expr, Param};
use std::collections::{BTreeMap, BTreeSet};

const STEP_LIMIT: usize = 24_000;
const PROOF_DEPTH: usize = 24;
const TERMS_PER_SORT: usize = 48;
const HINT_LIMIT: usize = 128;
const PROOF_LINE_WIDTH: usize = 80;

type Signatures = BTreeMap<String, (Vec<String>, String)>;
type Substitution = BTreeMap<String, Expr>;

pub fn reconstruct(goal: &Obligation, bindings: &[(String, Vec<Expr>)]) -> Result<String, String> {
    let mut reserved = goal.reserved.clone();
    reserved.extend(goal.locals.keys().cloned());
    reserved.extend(goal.signatures.keys().cloned());
    reserved.extend(goal.globals.keys().cloned());
    reserved.extend(goal.hypotheses.keys().cloned());
    for formula in goal
        .globals
        .values()
        .chain(goal.hypotheses.values())
        .chain([&goal.goal])
    {
        reserve_binders(formula, &mut reserved);
    }
    let mut facts = goal
        .hypotheses
        .iter()
        .chain(&goal.globals)
        .map(|(name, formula)| Fact {
            name: name.clone(),
            formula: formula.clone(),
        })
        .collect::<Vec<_>>();
    let hints = &bindings[..bindings.len().min(HINT_LIMIT)];
    let hinted_names: BTreeSet<_> = hints
        .iter()
        .filter_map(|(name, terms)| {
            (!terms.is_empty()
                && terms.iter().all(|term| {
                    term_sort(term, &goal.locals, &goal.signatures).is_some()
                        && render_term(term).is_some()
                }))
            .then_some(name.as_str())
        })
        .collect();
    facts.sort_by_key(|fact| !hinted_names.contains(fact.name.as_str()));
    let scope = Scope {
        id: 0,
        locals: goal.locals.clone(),
        facts,
    };
    let mut search = Search {
        signatures: &goal.signatures,
        hints,
        reserved,
        serial: 0,
        remaining: STEP_LIMIT,
        active: vec![],
    };
    search
        .prove(&scope, &goal.goal, PROOF_DEPTH)
        .ok_or_else(|| {
            if search.remaining == 0 {
                "proof reconstruction exhausted its search budget".into()
            } else {
                "no proof found by bounded reconstruction from the in-scope premises".into()
            }
        })
}

#[derive(Clone)]
struct Fact {
    name: String,
    formula: Expr,
}

#[derive(Clone)]
struct Scope {
    id: usize,
    locals: BTreeMap<String, String>,
    facts: Vec<Fact>,
}

struct Search<'a> {
    signatures: &'a Signatures,
    hints: &'a [(String, Vec<Expr>)],
    reserved: BTreeSet<String>,
    serial: usize,
    remaining: usize,
    active: Vec<(usize, Expr)>,
}

enum Step<'a> {
    Specialize(&'a Param),
    Apply(&'a Expr),
}

impl Search<'_> {
    fn charge(&mut self) -> bool {
        if self.remaining == 0 {
            return false;
        }
        self.remaining -= 1;
        true
    }

    fn fresh(&mut self, scope: &Scope, stem: &str) -> String {
        self.serial += 1;
        // Names can be reused across sibling proof arguments. Each extended
        // scope still gets a distinct identity for cycle detection.
        for suffix in 0.. {
            let name = if suffix == 0 {
                stem.to_owned()
            } else {
                format!("{stem}{suffix}")
            };
            if !self.reserved.contains(&name)
                && !scope.locals.contains_key(&name)
                && !scope.facts.iter().any(|fact| fact.name == name)
            {
                return name;
            }
        }
        unreachable!("a finite scope cannot use every suffix")
    }

    fn prove(&mut self, scope: &Scope, goal: &Expr, depth: usize) -> Option<String> {
        if depth == 0
            || !self.charge()
            || self
                .active
                .iter()
                .any(|(id, current)| *id == scope.id && same_formula(current, goal))
        {
            return None;
        }
        self.active.push((scope.id, goal.clone()));
        let result = self.try_rules(scope, goal, depth - 1);
        self.active.pop();
        result
    }

    fn try_rules(&mut self, scope: &Scope, goal: &Expr, depth: usize) -> Option<String> {
        for fact in &scope.facts {
            if !self.charge() {
                return None;
            }
            if same_formula(&fact.formula, goal) {
                return Some(fact.name.clone());
            }
        }
        match goal {
            Expr::Eq(lhs, rhs) => {
                if same_formula(lhs, rhs) {
                    return Some("refl".into());
                }
                if let (Expr::App(symbol, args), Expr::App(other, other_args)) =
                    (lhs.as_ref(), rhs.as_ref())
                    && symbol == other
                    && args.len() == other_args.len()
                    && let Some(proof) = self.congruence(scope, symbol, args, other_args, depth)
                {
                    return Some(proof);
                }
            }
            Expr::Forall(..) | Expr::Imp(..) => {
                if let Some(proof) = self.introduce(scope, goal, depth) {
                    return Some(proof);
                }
            }
            Expr::Or(left, right) => {
                for (name, part) in [("orLeft", left), ("orRight", right)] {
                    if let Some(proof) = self.prove(scope, part, depth) {
                        let mut result = name.to_owned();
                        append_group(&mut result, &[proof]);
                        return Some(result);
                    }
                }
            }
            _ => {}
        }
        let candidates = self.candidate_terms(scope, goal);
        for fact in &scope.facts {
            if let Some(proof) = self.use_fact(scope, fact, goal, &candidates, depth) {
                return Some(proof);
            }
            if self.remaining == 0 {
                break;
            }
        }
        None
    }

    fn introduce(&mut self, scope: &Scope, goal: &Expr, depth: usize) -> Option<String> {
        let mut inner = scope.clone();
        let mut current = goal.clone();
        let mut binders = vec![];
        while binders.len() < PROOF_DEPTH {
            let next = match &current {
                Expr::Forall(param, body) => {
                    let name = self.fresh(&inner, "x");
                    let next = substitute(
                        body,
                        &BTreeMap::from([(param.name.clone(), Expr::Name(name.clone()))]),
                    );
                    inner.locals.insert(name.clone(), param.sort.clone());
                    binders.push(name);
                    next
                }
                Expr::Imp(premise, conclusion) => {
                    let name = self.fresh(&inner, "hx");
                    inner.facts.insert(
                        0,
                        Fact {
                            name: name.clone(),
                            formula: *premise.clone(),
                        },
                    );
                    binders.push(name);
                    *conclusion.clone()
                }
                _ => break,
            };
            current = next;
            inner.id = self.serial;
        }
        self.prove(&inner, &current, depth)
            .map(|body| format!("fun {} => {body}", binders.join(" ")))
    }

    fn congruence(
        &mut self,
        scope: &Scope,
        symbol: &str,
        left: &[Expr],
        right: &[Expr],
        depth: usize,
    ) -> Option<String> {
        let mut slots = vec![];
        let mut proofs = vec![];
        for (a, b) in left.iter().zip(right) {
            if same_formula(a, b)
                && let Some(term) = render_term(a)
            {
                slots.push(term);
            } else {
                slots.push("_".to_owned());
                proofs.push(self.prove(
                    scope,
                    &Expr::Eq(Box::new(a.clone()), Box::new(b.clone())),
                    depth,
                )?);
            }
        }
        let mut result = format!("congr {symbol}");
        append_group(&mut result, &slots);
        append_group(&mut result, &proofs);
        Some(result)
    }

    fn candidate_terms(&self, scope: &Scope, goal: &Expr) -> BTreeMap<String, Vec<Expr>> {
        let mut candidates = Candidates {
            locals: &scope.locals,
            signatures: self.signatures,
            terms: BTreeMap::new(),
        };
        candidates.add_subterms(goal, &mut vec![]);
        for name in scope.locals.keys() {
            candidates.add(&Expr::Name(name.clone()), &[]);
        }
        for fact in &scope.facts {
            candidates.add_subterms(&fact.formula, &mut vec![]);
        }
        for (name, (args, _)) in self.signatures {
            if args.is_empty() {
                candidates.add(&Expr::Name(name.clone()), &[]);
            }
        }
        candidates.terms
    }

    fn use_fact(
        &mut self,
        scope: &Scope,
        fact: &Fact,
        goal: &Expr,
        candidates: &BTreeMap<String, Vec<Expr>>,
        depth: usize,
    ) -> Option<String> {
        let mut head = &fact.formula;
        let mut steps = vec![];
        let mut variables = BTreeMap::new();
        let mut params = vec![];
        loop {
            if !self.charge() || steps.len() >= PROOF_DEPTH {
                return None;
            }
            if !steps.is_empty() {
                let mut matcher = Matcher {
                    scope,
                    signatures: self.signatures,
                    variables: &variables,
                    assign: BTreeMap::new(),
                };
                if matcher.matches(head, goal) {
                    let mut arguments = vec![];
                    // Preserve the combination from each reported instantiation.
                    // Mixing hints from separate matches is ordinary fallback search.
                    for (_, terms) in self.hints.iter().filter(|(label, _)| label == &fact.name) {
                        let mut guided = matcher.assign.clone();
                        if terms.is_empty() || terms.len() > params.len() {
                            continue;
                        }
                        if params
                            .iter()
                            .zip(terms)
                            .all(|(param, term): (&Param, &Expr)| {
                                if term_sort(term, &scope.locals, self.signatures)
                                    != Some(param.sort.as_str())
                                    || render_term(term).is_none()
                                {
                                    return false;
                                }
                                if let Some(old) = guided.get(&param.name) {
                                    same_formula(old, term)
                                } else {
                                    guided.insert(param.name.clone(), term.clone());
                                    true
                                }
                            })
                            && let Some(args) = self.apply_steps(
                                scope,
                                &steps,
                                guided,
                                candidates,
                                depth,
                                &mut arguments,
                            )
                        {
                            return Some(render_application(&fact.name, &steps, &args));
                        }
                    }
                    if let Some(args) = self.apply_steps(
                        scope,
                        &steps,
                        matcher.assign,
                        candidates,
                        depth,
                        &mut arguments,
                    ) {
                        return Some(render_application(&fact.name, &steps, &args));
                    }
                }
            }
            match head {
                Expr::Forall(param, body) => {
                    if variables
                        .insert(param.name.as_str(), param.sort.as_str())
                        .is_some()
                    {
                        return None;
                    }
                    steps.push(Step::Specialize(param));
                    params.push(param.clone());
                    head = body;
                }
                Expr::Imp(premise, conclusion) => {
                    steps.push(Step::Apply(premise));
                    head = conclusion;
                }
                _ => return None,
            }
        }
    }

    fn apply_steps(
        &mut self,
        scope: &Scope,
        steps: &[Step<'_>],
        mut bindings: Substitution,
        candidates: &BTreeMap<String, Vec<Expr>>,
        depth: usize,
        arguments: &mut Vec<String>,
    ) -> Option<Vec<String>> {
        if !self.charge() {
            return None;
        }
        let Some((step, rest)) = steps.split_first() else {
            return Some(arguments.clone());
        };
        match step {
            Step::Apply(premise) => {
                let goal = substitute(premise, &bindings);
                let proof = self.prove(scope, &goal, depth)?;
                arguments.push(proof);
                let result = self.apply_steps(scope, rest, bindings, candidates, depth, arguments);
                arguments.pop();
                result
            }
            Step::Specialize(param) => {
                if let Some(term) = bindings.get(&param.name) {
                    arguments.push(render_term(term)?);
                    let result =
                        self.apply_steps(scope, rest, bindings, candidates, depth, arguments);
                    arguments.pop();
                    return result;
                }
                for term in candidates.get(&param.sort).into_iter().flatten() {
                    bindings.insert(param.name.clone(), term.clone());
                    arguments.push(render_term(term)?);
                    let result = self.apply_steps(
                        scope,
                        rest,
                        bindings.clone(),
                        candidates,
                        depth,
                        arguments,
                    );
                    arguments.pop();
                    if result.is_some() || self.remaining == 0 {
                        return result;
                    }
                }
                None
            }
        }
    }
}

fn render_application(name: &str, steps: &[Step<'_>], arguments: &[String]) -> String {
    debug_assert_eq!(steps.len(), arguments.len());
    let mut result = name.to_owned();
    let mut start = 0;
    while start < steps.len() {
        let end = if matches!(steps[start], Step::Specialize(_)) {
            start
                + steps[start..]
                    .iter()
                    .take_while(|step| matches!(step, Step::Specialize(_)))
                    .count()
        } else {
            start + 1
        };
        append_group(&mut result, &arguments[start..end]);
        start = end;
    }
    result
}

fn append_group(output: &mut String, arguments: &[String]) {
    let compact = arguments.join(", ");
    let column = output.rsplit('\n').next().unwrap_or_default().len();
    if !compact.contains('\n') && column + compact.len() + 2 <= PROOF_LINE_WIDTH {
        output.push('(');
        output.push_str(&compact);
        output.push(')');
        return;
    }

    output.push_str("(\n");
    for (index, arg) in arguments.iter().enumerate() {
        let mut lines = arg.lines().peekable();
        while let Some(line) = lines.next() {
            output.push_str("    ");
            output.push_str(line);
            if lines.peek().is_none() && index + 1 < arguments.len() {
                output.push(',');
            }
            output.push('\n');
        }
    }
    output.push(')');
}

fn render_term(term: &Expr) -> Option<String> {
    match term {
        Expr::Name(name) => Some(name.clone()),
        Expr::App(name, args) if args.is_empty() => Some(name.clone()),
        Expr::App(name, args) => {
            let rendered = args.iter().map(render_term).collect::<Option<Vec<_>>>()?;
            Some(format!("{name}({})", rendered.join(", ")))
        }
        _ => None,
    }
}

fn term_sort<'a>(
    term: &Expr,
    locals: &'a BTreeMap<String, String>,
    signatures: &'a Signatures,
) -> Option<&'a str> {
    fn application_sort<'a>(
        name: &str,
        args: &[Expr],
        locals: &'a BTreeMap<String, String>,
        signatures: &'a Signatures,
    ) -> Option<&'a str> {
        let (inputs, output) = signatures.get(name)?;
        (inputs.len() == args.len()
            && inputs.iter().zip(args).all(|(expected, arg)| {
                term_sort(arg, locals, signatures) == Some(expected.as_str())
            }))
        .then_some(output.as_str())
    }
    match term {
        Expr::Name(name) => locals
            .get(name)
            .map(String::as_str)
            .or_else(|| application_sort(name, &[], locals, signatures)),
        Expr::App(name, args) => application_sort(name, args, locals, signatures),
        _ => None,
    }
}

struct Candidates<'a> {
    locals: &'a BTreeMap<String, String>,
    signatures: &'a Signatures,
    terms: BTreeMap<String, Vec<Expr>>,
}

impl Candidates<'_> {
    fn add(&mut self, term: &Expr, bound: &[&str]) {
        if let Some(sort) = term_sort(term, self.locals, self.signatures) {
            let pool = self.terms.entry(sort.to_owned()).or_default();
            if pool.len() < TERMS_PER_SORT
                && !captures(term, bound)
                && !pool.iter().any(|seen| same_formula(seen, term))
            {
                pool.push(term.clone());
            }
        }
    }

    fn add_subterms<'a>(&mut self, term: &'a Expr, bound: &mut Vec<&'a str>) {
        match term {
            Expr::Name(..) => self.add(term, bound),
            Expr::App(_, args) => {
                self.add(term, bound);
                for arg in args {
                    self.add_subterms(arg, bound);
                }
            }
            Expr::Eq(a, b) | Expr::Imp(a, b) | Expr::Or(a, b) => {
                self.add_subterms(a, bound);
                self.add_subterms(b, bound);
            }
            Expr::Forall(param, body) => {
                bound.push(&param.name);
                self.add_subterms(body, bound);
                bound.pop();
            }
            Expr::False => {}
        }
    }
}

fn reserve_binders(formula: &Expr, names: &mut BTreeSet<String>) {
    match formula {
        Expr::Forall(param, body) => {
            names.insert(param.name.clone());
            reserve_binders(body, names);
        }
        Expr::App(_, args) => {
            for arg in args {
                reserve_binders(arg, names);
            }
        }
        Expr::Eq(a, b) | Expr::Imp(a, b) | Expr::Or(a, b) => {
            reserve_binders(a, names);
            reserve_binders(b, names);
        }
        _ => {}
    }
}

fn captures(term: &Expr, bound: &[&str]) -> bool {
    match term {
        Expr::Name(name) => bound.contains(&name.as_str()),
        Expr::App(_, xs) => xs.iter().any(|x| captures(x, bound)),
        _ => false,
    }
}

fn substitute(expr: &Expr, bindings: &Substitution) -> Expr {
    // Substitution values are sort-checked first-order terms from the
    // current scope. Exported binder names and generated locals are disjoint.
    match expr {
        Expr::Name(s) => bindings.get(s).unwrap_or(expr).clone(),
        Expr::App(f, args) => Expr::App(
            f.clone(),
            args.iter().map(|a| substitute(a, bindings)).collect(),
        ),
        Expr::Eq(a, b) => Expr::Eq(
            Box::new(substitute(a, bindings)),
            Box::new(substitute(b, bindings)),
        ),
        Expr::Imp(a, b) => Expr::Imp(
            Box::new(substitute(a, bindings)),
            Box::new(substitute(b, bindings)),
        ),
        Expr::Or(a, b) => Expr::Or(
            Box::new(substitute(a, bindings)),
            Box::new(substitute(b, bindings)),
        ),
        Expr::Forall(p, body) if bindings.contains_key(&p.name) => {
            let mut inner = bindings.clone();
            inner.remove(&p.name);
            Expr::Forall(p.clone(), Box::new(substitute(body, &inner)))
        }
        Expr::Forall(p, body) => Expr::Forall(p.clone(), Box::new(substitute(body, bindings))),
        Expr::False => Expr::False,
    }
}

struct Matcher<'a> {
    scope: &'a Scope,
    signatures: &'a Signatures,
    variables: &'a BTreeMap<&'a str, &'a str>,
    assign: Substitution,
}

impl Matcher<'_> {
    fn matches(&mut self, pattern: &Expr, target: &Expr) -> bool {
        match_expr(pattern, target, &mut vec![], &mut |name, term, bound| {
            let expected = self.variables.get(name)?;
            if term_sort(term, &self.scope.locals, self.signatures) != Some(*expected)
                || render_term(term).is_none()
                || captures(term, &bound.iter().map(|pair| pair.1).collect::<Vec<_>>())
            {
                return Some(false);
            }
            if let Some(old) = self.assign.get(name) {
                Some(same_formula(old, term))
            } else {
                self.assign.insert(name.to_owned(), term.clone());
                Some(true)
            }
        })
    }
}

fn same_formula(a: &Expr, b: &Expr) -> bool {
    match_expr(a, b, &mut vec![], &mut |_, _, _| None)
}

fn match_expr<'a>(
    pattern: &'a Expr,
    target: &'a Expr,
    bound: &mut Vec<(&'a str, &'a str)>,
    variable: &mut impl FnMut(&str, &Expr, &[(&str, &str)]) -> Option<bool>,
) -> bool {
    if let Expr::Name(name) = pattern {
        let index = bound.iter().rposition(|(left, _)| left == name);
        if let Some(index) = index {
            return matches!(target, Expr::Name(other)
                if bound.iter().rposition(|(_, right)| right == other) == Some(index));
        }
        if let Some(result) = variable(name, target, bound) {
            return result;
        }
        return match target {
            Expr::Name(other) => name == other && !bound.iter().any(|(_, right)| right == other),
            Expr::App(other, args) => name == other && args.is_empty(),
            _ => false,
        };
    }
    match (pattern, target) {
        (Expr::App(f, xs), Expr::App(g, ys)) => {
            f == g
                && xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys)
                    .all(|(x, y)| match_expr(x, y, bound, variable))
        }
        (Expr::App(f, xs), Expr::Name(g)) => {
            f == g && xs.is_empty() && !bound.iter().any(|(_, right)| right == g)
        }
        (Expr::Eq(a, b), Expr::Eq(c, d))
        | (Expr::Imp(a, b), Expr::Imp(c, d))
        | (Expr::Or(a, b), Expr::Or(c, d)) => {
            match_expr(a, c, bound, variable) && match_expr(b, d, bound, variable)
        }
        (Expr::Forall(p, a), Expr::Forall(q, b)) if p.sort == q.sort => {
            bound.push((&p.name, &q.name));
            let result = match_expr(a, b, bound, variable);
            bound.pop();
            result
        }
        (Expr::False, Expr::False) => true,
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn name(s: &str) -> Expr {
        Expr::Name(s.into())
    }

    fn app(f: &str, args: impl Into<Vec<Expr>>) -> Expr {
        Expr::App(f.into(), args.into())
    }

    fn all(x: &str, sort: &str, body: Expr) -> Expr {
        Expr::Forall(
            Param {
                name: x.into(),
                sort: sort.into(),
            },
            Box::new(body),
        )
    }

    fn implies(a: Expr, b: Expr) -> Expr {
        Expr::Imp(Box::new(a), Box::new(b))
    }

    fn eq(a: Expr, b: Expr) -> Expr {
        Expr::Eq(Box::new(a), Box::new(b))
    }

    fn obligation(goal: Expr) -> Obligation {
        Obligation {
            theorem: "demo".into(),
            case: None,
            auto: true,
            locals: BTreeMap::new(),
            globals: BTreeMap::new(),
            hypotheses: BTreeMap::new(),
            goal,
            original: String::new(),
            signatures: BTreeMap::new(),
            reserved: BTreeSet::new(),
        }
    }

    fn declares(goal: &mut Obligation, f: &str, inputs: &[&str], result: &str) {
        goal.signatures.insert(
            f.into(),
            (
                inputs.iter().map(|s| s.to_string()).collect(),
                result.into(),
            ),
        );
    }

    #[test]
    fn reconstructs_a_renamed_chain_with_noise_and_wrong_hints() {
        let node = name("origin");
        let next = |x| app("advance", [x]);
        let live = |x| app("live", [x]);
        let mut goal = obligation(live(next(next(node.clone()))));
        declares(&mut goal, "advance", &["Node"], "Node");
        declares(&mut goal, "live", &["Node"], "Bool");
        goal.locals.insert("origin".into(), "Node".into());
        goal.globals.insert(
            "promote".into(),
            all(
                "step",
                "Node",
                implies(live(name("step")), live(next(name("step")))),
            ),
        );
        goal.hypotheses.insert("seed".into(), live(node));
        goal.hypotheses.insert("noise".into(), app("unrelated", []));
        let bindings = [
            ("promote".into(), vec![name("unknown_skolem")]),
            ("promote".into(), vec![name("_")]),
            ("promote".into(), vec![app("advance", [])]),
        ];
        assert_eq!(
            reconstruct(&goal, &bindings).unwrap(),
            "promote(advance(origin))(promote(origin)(seed))",
        );
    }

    #[test]
    fn a_valid_hint_prioritizes_a_provable_specialization() {
        let eligible = |x| app("eligible", [x]);
        let mut goal = obligation(app("approved", []));
        declares(&mut goal, "eligible", &["Person"], "Bool");
        declares(&mut goal, "approved", &[], "Bool");
        for (n, ty) in [
            ("alice", "Person"),
            ("bob", "Person"),
            ("carol", "Person"),
            ("floor", "Level"),
        ] {
            goal.locals.insert(n.into(), ty.into());
        }
        goal.globals.insert(
            "admit".into(),
            all(
                "who",
                "Person",
                implies(eligible(name("who")), app("approved", [])),
            ),
        );
        goal.hypotheses
            .insert("okAlice".into(), eligible(name("alice")));
        goal.hypotheses
            .insert("okBob".into(), eligible(name("bob")));
        assert_eq!(reconstruct(&goal, &[]).unwrap(), "admit(alice)(okAlice)");
        let bindings = [
            ("ignored".into(), vec![name("bob")]),
            ("admit".into(), vec![name("floor")]),
            ("admit".into(), vec![name("carol")]),
            ("admit".into(), vec![name("bob")]),
        ];
        assert_eq!(reconstruct(&goal, &bindings).unwrap(), "admit(bob)(okBob)");
        assert_eq!(
            reconstruct(&goal, &[("admit".into(), vec![name("carol")])]).unwrap(),
            "admit(alice)(okAlice)",
        );
    }

    #[test]
    fn sibling_proofs_use_the_corresponding_disjunction_intro() {
        let read = |store, key| app("read", [name(store), key]);
        let keys = |key, expr| app("keys", [key, name(expr)]);
        let same_on = |key: Expr| eq(read("s", key.clone()), read("t", key));
        let eval = |expr, store| app("evaluate", [name(expr), name(store)]);
        let child_eq = |expr| eq(eval(expr, "s"), eval(expr, "t"));
        let combine = |store| {
            app(
                "combine",
                [name("operator"), eval("a", store), eval("b", store)],
            )
        };
        let mut goal = obligation(eq(combine("s"), combine("t")));
        for (p, ty) in [
            ("s", "Store"),
            ("t", "Store"),
            ("a", "Tree"),
            ("b", "Tree"),
            ("operator", "Operator"),
        ] {
            goal.locals.insert(p.into(), ty.into());
        }
        declares(&mut goal, "read", &["Store", "Key"], "Value");
        declares(&mut goal, "keys", &["Key", "Tree"], "Bool");
        declares(&mut goal, "evaluate", &["Tree", "Store"], "Value");
        declares(
            &mut goal,
            "combine",
            &["Operator", "Value", "Value"],
            "Value",
        );
        let x = "key";
        let parent = Expr::Or(Box::new(keys(name(x), "a")), Box::new(keys(name(x), "b")));
        goal.hypotheses.insert(
            "onParent".into(),
            all(x, "Key", implies(parent, same_on(name(x)))),
        );
        for (fact, child, bound) in [("ihA", "a", "k1"), ("ihB", "b", "k2")] {
            goal.hypotheses.insert(
                fact.into(),
                implies(
                    all(
                        bound,
                        "Key",
                        implies(keys(name(bound), child), same_on(name(bound))),
                    ),
                    child_eq(child),
                ),
            );
        }
        let proof = reconstruct(&goal, &[]).unwrap();
        assert_eq!(
            proof,
            concat!(
                "congr combine(operator, _, _)(\n",
                "    ihA(fun x hx => onParent(x)(orLeft(hx))),\n",
                "    ihB(fun x hx => onParent(x)(orRight(hx)))\n",
                ")",
            ),
        );
    }

    #[test]
    fn introduction_names_avoid_reserved_globals_and_active_bindings() {
        let mut goal = obligation(all(
            "key",
            "S",
            all(
                "other",
                "S",
                implies(app("p", [name("key")]), app("p", [name("key")])),
            ),
        ));
        declares(&mut goal, "p", &["S"], "Bool");
        goal.reserved.insert("x".into());
        goal.locals.insert("x1".into(), "S".into());
        goal.hypotheses.insert("hx".into(), Expr::False);
        assert_eq!(reconstruct(&goal, &[]).unwrap(), "fun x2 x3 hx1 => hx1");
    }

    #[test]
    fn rendering_groups_term_arguments_across_each_universal_prefix() {
        let var = Param {
            name: "i".into(),
            sort: "S".into(),
        };
        let formula = Expr::False;
        let steps = [
            Step::Specialize(&var),
            Step::Specialize(&var),
            Step::Apply(&formula),
            Step::Specialize(&var),
            Step::Specialize(&var),
            Step::Apply(&formula),
            Step::Apply(&formula),
        ];
        let args = ["a", "f(b)", "h", "c", "g(d)", "h1", "h2"].map(str::to_owned);
        assert_eq!(
            render_application("lemma", &steps, &args),
            "lemma(a, f(b))(h)(c, g(d))(h1)(h2)"
        );
    }

    #[test]
    fn unsupported_consequence_of_inconsistency_does_not_produce_a_proof() {
        let mut goal = obligation(app("unsupported", []));
        declares(&mut goal, "unsupported", &[], "Bool");
        goal.hypotheses.insert("contradiction".into(), Expr::False);
        assert!(reconstruct(&goal, &[]).is_err());
    }

    #[test]
    fn matching_cannot_assign_distinct_values_to_one_binder() {
        let mut goal = obligation(app("rel", [name("a"), name("b")]));
        declares(&mut goal, "rel", &["S", "S"], "Bool");
        goal.locals
            .extend([("a".into(), "S".into()), ("b".into(), "S".into())]);
        goal.globals.insert(
            "diagonal".into(),
            all("x", "S", app("rel", [name("x"), name("x")])),
        );
        assert!(reconstruct(&goal, &[]).is_err());
    }
}
