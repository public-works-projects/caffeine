//! Typed first-order terms and definitions checked independently of proof replay.
use crate::syntax::{Constructor, Decl, DeclKind, Equation, Error, Expr, Param, Pos};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::Arc;

const BOOL: &str = "Bool";
const EXPRESSION_DEPTH: usize = 256;
const REDUCTION_STEPS: usize = 50_000;

pub type Locals = BTreeMap<String, String>;

/// Its fields are private so source expressions enter Core only through lowering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Term(Arc<Node>);

#[derive(Debug, PartialEq, Eq)]
struct Node {
    sort: Arc<str>,
    kind: Kind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Kind {
    Local(String),
    Bound(usize),
    App(String, Vec<Term>),
    Eq(Term, Term),
    Or(Term, Term),
    Imp(Term, Term),
    Forall(Arc<str>, Term),
    False,
}

impl Term {
    fn new(sort: impl Into<Arc<str>>, kind: Kind) -> Self {
        Self(Arc::new(Node {
            sort: sort.into(),
            kind,
        }))
    }

    fn with_kind(&self, kind: Kind) -> Self {
        Self::new(Arc::clone(&self.0.sort), kind)
    }

    fn kind(&self) -> &Kind {
        &self.0.kind
    }

    pub fn sort(&self) -> &str {
        &self.0.sort
    }

    pub fn as_imp(&self) -> Option<(&Term, &Term)> {
        match self.kind() {
            Kind::Imp(left, right) => Some((left, right)),
            _ => None,
        }
    }

    pub fn as_eq(&self) -> Option<(&Term, &Term)> {
        match self.kind() {
            Kind::Eq(left, right) => Some((left, right)),
            _ => None,
        }
    }

    pub fn as_or(&self) -> Option<(&Term, &Term)> {
        match self.kind() {
            Kind::Or(left, right) => Some((left, right)),
            _ => None,
        }
    }

    pub fn as_forall(&self) -> Option<&str> {
        match self.kind() {
            Kind::Forall(sort, _) => Some(sort),
            _ => None,
        }
    }

    pub fn as_app(&self) -> Option<(&str, &[Term])> {
        match self.kind() {
            Kind::App(name, args) => Some((name, args)),
            _ => None,
        }
    }

    pub fn imp(left: Term, right: Term) -> Term {
        assert_eq!(left.sort(), BOOL);
        assert_eq!(right.sort(), BOOL);
        Self::new(BOOL, Kind::Imp(left, right))
    }

    /// Closes the named local in a Boolean term. Both belong to the same
    /// typed local context. Existing bound occurrences remain bound.
    pub fn forall(param: &Param, body: Term) -> Term {
        assert_eq!(body.sort(), BOOL);
        let closed = body.visit(0, &mut |t, depth| match t.kind() {
            Kind::Local(name) if name == &param.name => {
                assert_eq!(t.sort(), param.sort);
                Some(t.with_kind(Kind::Bound(depth)))
            }
            Kind::Bound(index) if *index >= depth => Some(t.with_kind(Kind::Bound(index + 1))),
            _ => None,
        });
        Self::new(BOOL, Kind::Forall(param.sort.as_str().into(), closed))
    }

    /// Opens the outer universal binder. The caller checks that the argument
    /// has the bound sort and is well scoped in the surrounding context.
    pub fn instantiate(&self, value: &Term) -> Term {
        let Kind::Forall(sort, body) = self.kind() else {
            panic!("instantiate requires a universally quantified term");
        };
        assert_eq!(sort.as_ref(), value.sort());
        body.visit(0, &mut |t, depth| match t.kind() {
            Kind::Bound(index) if *index == depth => Some(value.shift(depth)),
            Kind::Bound(index) if *index > depth => Some(t.with_kind(Kind::Bound(index - 1))),
            _ => None,
        })
    }

    fn shift(&self, amount: usize) -> Term {
        if amount == 0 {
            return self.clone();
        }
        self.visit(0, &mut |t, depth| match t.kind() {
            Kind::Bound(index) if *index >= depth => Some(t.with_kind(Kind::Bound(index + amount))),
            _ => None,
        })
    }

    /// Simultaneous substitution of same-sort terms for named locals.
    /// In particular, the visitor never substitutes into a replacement.
    pub fn subst(&self, names: &BTreeMap<String, Term>) -> Term {
        self.visit(0, &mut |t, depth| match t.kind() {
            Kind::Local(name) => names.get(name).map(|value| {
                assert_eq!(t.sort(), value.sort());
                value.shift(depth)
            }),
            _ => None,
        })
    }

    pub fn contains_local(&self, name: &str) -> bool {
        match self.kind() {
            Kind::Local(local) => local == name,
            Kind::App(_, args) => args.iter().any(|arg| arg.contains_local(name)),
            Kind::Eq(left, right) | Kind::Or(left, right) | Kind::Imp(left, right) => {
                left.contains_local(name) || right.contains_local(name)
            }
            Kind::Forall(_, body) => body.contains_local(name),
            Kind::Bound(_) | Kind::False => false,
        }
    }

    fn local_name(&self) -> Option<&str> {
        match self.kind() {
            Kind::Local(name) => Some(name),
            _ => None,
        }
    }

    fn visit(&self, depth: usize, replace: &mut impl FnMut(&Term, usize) -> Option<Term>) -> Term {
        if let Some(term) = replace(self, depth) {
            return term;
        }
        let kind = match self.kind() {
            Kind::App(name, args) => {
                let new_args: Vec<_> = args.iter().map(|arg| arg.visit(depth, replace)).collect();
                if args
                    .iter()
                    .zip(&new_args)
                    .all(|(old, new)| old.same_node(new))
                {
                    return self.clone();
                }
                Kind::App(name.clone(), new_args)
            }
            Kind::Eq(left, right) | Kind::Or(left, right) | Kind::Imp(left, right) => {
                let new_left = left.visit(depth, replace);
                let new_right = right.visit(depth, replace);
                if left.same_node(&new_left) && right.same_node(&new_right) {
                    return self.clone();
                }
                match self.kind() {
                    Kind::Eq(..) => Kind::Eq(new_left, new_right),
                    Kind::Or(..) => Kind::Or(new_left, new_right),
                    _ => Kind::Imp(new_left, new_right),
                }
            }
            Kind::Forall(sort, body) => {
                let new_body = body.visit(depth + 1, replace);
                if body.same_node(&new_body) {
                    return self.clone();
                }
                Kind::Forall(sort.clone(), new_body)
            }
            _ => return self.clone(),
        };
        self.with_kind(kind)
    }

    fn same_node(&self, rhs: &Term) -> bool {
        Arc::ptr_eq(&self.0, &rhs.0)
    }

    fn reserve_names(&self, names: &mut BTreeSet<String>) {
        match self.kind() {
            Kind::Local(name) => {
                names.insert(name.clone());
            }
            Kind::App(name, args) => {
                names.insert(name.clone());
                for arg in args {
                    arg.reserve_names(names);
                }
            }
            Kind::Eq(a, b) | Kind::Or(a, b) | Kind::Imp(a, b) => {
                a.reserve_names(names);
                b.reserve_names(names);
            }
            Kind::Forall(_, body) => body.reserve_names(names),
            Kind::Bound(_) | Kind::False => (),
        }
    }

    pub(crate) fn to_expr(&self, reserved: &BTreeSet<String>) -> Expr {
        let mut names = reserved.clone();
        self.reserve_names(&mut names);
        self.reify(&mut Vec::new(), &mut names)
    }

    fn reify(&self, bound: &mut Vec<String>, names: &mut BTreeSet<String>) -> Expr {
        match self.kind() {
            Kind::Local(name) => Expr::Name(name.clone()),
            Kind::Bound(index) => {
                let name = bound
                    .iter()
                    .rev()
                    .nth(*index)
                    .expect("well-scoped Core term");
                Expr::Name(name.clone())
            }
            Kind::App(name, args) if args.is_empty() => Expr::Name(name.clone()),
            Kind::App(name, args) => Expr::App(
                name.clone(),
                args.iter().map(|arg| arg.reify(bound, names)).collect(),
            ),
            Kind::Eq(left, right) | Kind::Or(left, right) | Kind::Imp(left, right) => {
                let left = Box::new(left.reify(bound, names));
                let right = Box::new(right.reify(bound, names));
                match self.kind() {
                    Kind::Eq(..) => Expr::Eq(left, right),
                    Kind::Or(..) => Expr::Or(left, right),
                    _ => Expr::Imp(left, right),
                }
            }
            Kind::Forall(sort, body) => {
                let name = fresh_binder(names);
                bound.push(name.clone());
                let body = body.reify(bound, names);
                bound.pop();
                Expr::Forall(
                    Param {
                        name,
                        sort: sort.to_string(),
                    },
                    Box::new(body),
                )
            }
            Kind::False => Expr::False,
        }
    }

    fn write_term(
        &self,
        out: &mut fmt::Formatter<'_>,
        bound: &mut Vec<String>,
        names: &mut BTreeSet<String>,
    ) -> fmt::Result {
        match self.kind() {
            Kind::Local(name) => out.write_str(name),
            Kind::Bound(index) => {
                if let Some(name) = bound.iter().rev().nth(*index) {
                    out.write_str(name)
                } else {
                    write!(out, "<bound {index}>")
                }
            }
            Kind::App(name, args) => {
                out.write_str(name)?;
                if args.is_empty() {
                    return Ok(());
                }
                out.write_str("(")?;
                for (index, arg) in args.iter().enumerate() {
                    if index > 0 {
                        out.write_str(", ")?;
                    }
                    arg.write_term(out, bound, names)?;
                }
                out.write_str(")")
            }
            Kind::Eq(left, right) | Kind::Or(left, right) | Kind::Imp(left, right) => {
                let op = match self.kind() {
                    Kind::Eq(_, _) => " = ",
                    Kind::Or(_, _) => " or ",
                    _ => " implies ",
                };
                out.write_str("(")?;
                left.write_term(out, bound, names)?;
                out.write_str(op)?;
                right.write_term(out, bound, names)?;
                out.write_str(")")
            }
            Kind::Forall(sort, body) => {
                let name = fresh_binder(names);
                write!(out, "(forall {name}: {sort}. ")?;
                bound.push(name);
                body.write_term(out, bound, names)?;
                bound.pop();
                out.write_str(")")
            }
            Kind::False => out.write_str("false"),
        }
    }
}

fn fresh_binder(names: &mut BTreeSet<String>) -> String {
    (0..)
        .map(|index| format!("v{index}"))
        .find(|name| names.insert(name.clone()))
        .expect("fresh binder")
}

impl fmt::Display for Term {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut names = BTreeSet::new();
        self.reserve_names(&mut names);
        self.write_term(out, &mut Vec::new(), &mut names)
    }
}

#[derive(Clone)]
struct Signature {
    inputs: Vec<String>,
    output: String,
}

#[derive(Clone)]
enum Definition {
    Plain(Clause),
    Structural {
        argument: usize,
        clauses: BTreeMap<String, Clause>,
    },
}

#[derive(Clone)]
struct Clause {
    arguments: Vec<Pattern>,
    rhs: Term,
}

#[derive(Clone)]
enum Pattern {
    Variable(String),
    Constructor { name: String, fields: Vec<String> },
}

#[derive(Clone, Default)]
pub struct Env {
    sorts: BTreeSet<String>,
    signatures: BTreeMap<String, Signature>,
    datatypes: BTreeMap<String, Vec<Constructor>>,
    definitions: BTreeMap<String, Definition>,
}

impl Env {
    pub fn known(&self, name: &str) -> bool {
        self.is_sort(name) || self.signatures.contains_key(name) || name == "false"
    }

    pub fn is_sort(&self, name: &str) -> bool {
        name == BOOL || self.sorts.contains(name)
    }

    pub fn constructors(&self, sort: &str) -> Option<&[Constructor]> {
        self.datatypes.get(sort).map(Vec::as_slice)
    }

    pub(crate) fn signatures(&self) -> BTreeMap<String, (Vec<String>, String)> {
        self.signatures
            .iter()
            .map(|(name, sig)| (name.clone(), (sig.inputs.clone(), sig.output.clone())))
            .collect()
    }

    pub(crate) fn names(&self) -> impl Iterator<Item = &String> {
        self.signatures.keys().chain(&self.sorts)
    }

    fn require_fresh(&self, name: &str, pos: Pos) -> Result<(), Error> {
        if self.known(name) {
            Err(pos.error(format!("name `{name}` is already declared")))
        } else {
            Ok(())
        }
    }

    fn require_sort(&self, sort: &str, pos: Pos) -> Result<(), Error> {
        if !self.is_sort(sort) {
            return Err(pos.error(format!("unknown sort `{sort}`")));
        }
        Ok(())
    }

    pub fn declare(&mut self, decl: &Decl) -> Result<(), Error> {
        let Decl { name, kind, pos } = decl;
        self.require_fresh(name, *pos)?;
        match kind {
            DeclKind::Sort => {
                self.sorts.insert(name.clone());
            }
            DeclKind::Function(inputs, output) => {
                for sort in inputs.iter().chain([output]) {
                    self.require_sort(sort, *pos)?;
                }
                self.signatures.insert(
                    name.clone(),
                    Signature {
                        inputs: inputs.clone(),
                        output: output.clone(),
                    },
                );
            }
            DeclKind::Data(constructors) => self.declare_data(name, constructors, *pos)?,
            DeclKind::Def(params, output, equations) => {
                self.declare_def(name, params, output, equations, *pos)?;
            }
            _ => return Err(pos.error("expected a sort, function, datatype, or definition")),
        }
        Ok(())
    }

    fn declare_data(
        &mut self,
        name: &str,
        constructors: &[Constructor],
        pos: Pos,
    ) -> Result<(), Error> {
        let mut names = BTreeSet::new();
        let mut has_base = false;
        for constructor in constructors {
            self.require_fresh(&constructor.name, pos)?;
            if constructor.name == name || !names.insert(&constructor.name) {
                return Err(pos.error(format!("duplicate constructor `{}`", constructor.name)));
            }
            let mut recursive = false;
            for field in &constructor.fields {
                if field == name {
                    recursive = true;
                } else {
                    self.require_sort(field, pos)?;
                }
            }
            has_base |= !recursive;
        }
        if !has_base {
            return Err(pos.error(format!(
                "datatype `{name}` needs a constructor with no recursive fields"
            )));
        }
        self.sorts.insert(name.into());
        self.datatypes.insert(name.into(), constructors.to_vec());
        for constructor in constructors {
            self.signatures.insert(
                constructor.name.clone(),
                Signature {
                    inputs: constructor.fields.clone(),
                    output: name.into(),
                },
            );
        }
        Ok(())
    }

    pub fn lower(&self, e: &Expr, locals: &Locals, pos: Pos) -> Result<Term, Error> {
        self.lower_at(e, locals, &mut Vec::new(), pos, 0)
    }

    fn lower_at(
        &self,
        expr: &Expr,
        locals: &Locals,
        bound: &mut Vec<Param>,
        pos: Pos,
        depth: usize,
    ) -> Result<Term, Error> {
        if depth >= EXPRESSION_DEPTH {
            return Err(pos.error("expression nesting limit exceeded"));
        }
        match expr {
            Expr::Name(name) => {
                if let Some((index, param)) = bound
                    .iter()
                    .rev()
                    .enumerate()
                    .find(|(_, p)| p.name == *name)
                {
                    return Ok(Term::new(param.sort.as_str(), Kind::Bound(index)));
                }
                if let Some(sort) = locals.get(name) {
                    self.require_sort(sort, pos)?;
                    return Ok(Term::new(sort.as_str(), Kind::Local(name.clone())));
                }
                self.lower_app(name, Vec::new(), pos)
            }
            Expr::App(name, args) => {
                if locals.contains_key(name) || bound.iter().any(|p| p.name == *name) {
                    return Err(
                        pos.error(format!("local `{name}` cannot be applied as a function"))
                    );
                }
                let args = args
                    .iter()
                    .map(|arg| self.lower_at(arg, locals, bound, pos, depth + 1))
                    .collect::<Result<Vec<_>, _>>()?;
                self.lower_app(name, args, pos)
            }
            Expr::Eq(left, right) | Expr::Or(left, right) | Expr::Imp(left, right) => {
                let left = self.lower_at(left, locals, bound, pos, depth + 1)?;
                let right = self.lower_at(right, locals, bound, pos, depth + 1)?;
                let kind = match expr {
                    Expr::Eq(_, _) => {
                        expect_sort(&right, left.sort(), pos)?;
                        Kind::Eq(left, right)
                    }
                    _ => {
                        expect_sort(&left, BOOL, pos)?;
                        expect_sort(&right, BOOL, pos)?;
                        if matches!(expr, Expr::Or(..)) {
                            Kind::Or(left, right)
                        } else {
                            Kind::Imp(left, right)
                        }
                    }
                };
                Ok(Term::new(BOOL, kind))
            }
            Expr::Forall(param, body) => {
                self.require_fresh(&param.name, pos)?;
                self.require_sort(&param.sort, pos)?;
                if locals.contains_key(&param.name) || bound.iter().any(|p| p.name == param.name) {
                    return Err(pos.error(format!("binder `{}` shadows a local", param.name)));
                }
                bound.push(param.clone());
                let body = self.lower_at(body, locals, bound, pos, depth + 1);
                bound.pop();
                let body = body?;
                expect_sort(&body, BOOL, pos)?;
                Ok(Term::new(
                    BOOL,
                    Kind::Forall(param.sort.as_str().into(), body),
                ))
            }
            Expr::False => Ok(Term::new(BOOL, Kind::False)),
        }
    }

    fn lower_app(&self, name: &str, args: Vec<Term>, pos: Pos) -> Result<Term, Error> {
        let signature = self
            .signatures
            .get(name)
            .ok_or_else(|| pos.error(format!("unknown term or function `{name}`")))?;
        if args.len() != signature.inputs.len() {
            return Err(pos.error(format!(
                "`{name}` expects {} arguments, got {}",
                signature.inputs.len(),
                args.len()
            )));
        }
        for (arg, input) in args.iter().zip(&signature.inputs) {
            expect_sort(arg, input, pos)?;
        }
        Ok(Term::new(
            signature.output.as_str(),
            Kind::App(name.into(), args),
        ))
    }
}

fn expect_sort(term: &Term, sort: &str, pos: Pos) -> Result<(), Error> {
    if term.sort() != sort {
        return Err(pos.error(format!(
            "expected sort `{sort}`, got `{}` in `{term}`",
            term.sort()
        )));
    }
    Ok(())
}

impl Term {
    /// Constructs an equality from two terms of the same sort.
    pub fn eq(left: Term, right: Term) -> Term {
        assert_eq!(left.sort(), right.sort());
        Term::new(BOOL, Kind::Eq(left, right))
    }

    fn check_recursion(
        &self,
        definition: &str,
        allowed: Option<&Descent<'_>>,
        pos: Pos,
    ) -> Result<(), Error> {
        match self.kind() {
            Kind::App(name, args) => {
                if name == definition {
                    let Some(Descent {
                        index,
                        children,
                        unchanged,
                    }) = allowed
                    else {
                        return Err(pos.error(format!(
                            "recursive definition `{name}` must match on a datatype argument"
                        )));
                    };
                    if !args[*index]
                        .local_name()
                        .is_some_and(|child| children.contains(child))
                    {
                        return Err(pos.error(format!(
                            "recursive call of `{name}` must use an immediate recursive child"
                        )));
                    }
                    for (i, arg) in args.iter().enumerate() {
                        if i != *index && arg.local_name() != unchanged[i].as_deref() {
                            return Err(pos.error(format!(
                                "recursive call of `{name}` changes nonstructural argument {}",
                                i + 1
                            )));
                        }
                    }
                }
                for arg in args {
                    arg.check_recursion(definition, allowed, pos)?;
                }
            }
            Kind::Eq(a, b) | Kind::Or(a, b) | Kind::Imp(a, b) => {
                a.check_recursion(definition, allowed, pos)?;
                b.check_recursion(definition, allowed, pos)?;
            }
            Kind::Forall(_, body) => body.check_recursion(definition, allowed, pos)?,
            _ => (),
        }
        Ok(())
    }
}

struct Descent<'a> {
    index: usize,
    children: BTreeSet<&'a str>,
    unchanged: Vec<Option<String>>,
}

impl Env {
    fn declare_def(
        &mut self,
        name: &str,
        params: &[Param],
        output: &str,
        equations: &[Equation],
        pos: Pos,
    ) -> Result<(), Error> {
        self.require_sort(output, pos)?;
        if equations.is_empty() {
            return Err(pos.error(format!("definition `{name}` has no equations")));
        }
        let signature = Signature {
            inputs: params.iter().map(|param| param.sort.clone()).collect(),
            output: output.into(),
        };
        let mut header = Locals::new();
        for param in params {
            if param.name == name {
                return Err(pos.error(format!("parameter `{name}` shadows the definition")));
            }
            self.require_sort(&param.sort, pos)?;
            self.bind(&mut header, &param.name, &param.sort, pos)?;
        }

        // During elaboration the definition is visible by type, but only a
        // successfully verified definition can later participate in normalization.
        let mut checking = self.clone();
        checking.signatures.insert(name.into(), signature.clone());
        let checked = equations
            .iter()
            .map(|eq| checking.validate_equation(name, &signature, eq))
            .collect::<Result<Vec<_>, _>>()?;
        let body = match checked[0].index {
            None => {
                if checked.len() != 1 {
                    return Err(pos.error(format!(
                        "definition `{name}` without a constructor pattern needs exactly one equation"
                    )));
                }
                Definition::Plain(checked.into_iter().next().expect("nonempty").clause)
            }
            Some(argument) => {
                let sort = &signature.inputs[argument];
                let constructors = self
                    .constructors(sort)
                    .expect("the structural argument has a datatype sort");
                let mut clauses = BTreeMap::new();
                for matched in checked {
                    let Some(constructor) = matched
                        .constructor
                        .filter(|_| matched.index == Some(argument))
                    else {
                        return Err(matched.pos.error(format!(
                            "all equations for `{name}` must match argument {}",
                            argument + 1
                        )));
                    };
                    if clauses
                        .insert(constructor.clone(), matched.clause)
                        .is_some()
                    {
                        return Err(matched.pos.error(format!(
                            "duplicate equation for constructor `{constructor}`"
                        )));
                    }
                }
                for constructor in constructors {
                    if !clauses.contains_key(&constructor.name) {
                        return Err(pos.error(format!(
                            "definition `{name}` is missing a case for `{}`",
                            constructor.name
                        )));
                    }
                }
                Definition::Structural { argument, clauses }
            }
        };
        self.signatures.insert(name.into(), signature);
        self.definitions.insert(name.into(), body);
        Ok(())
    }

    fn bind(&self, locals: &mut Locals, name: &str, sort: &str, pos: Pos) -> Result<(), Error> {
        self.require_fresh(name, pos)?;
        if locals.insert(name.into(), sort.into()).is_some() {
            return Err(pos.error(format!("duplicate variable `{name}` in definition")));
        }
        Ok(())
    }

    fn validate_equation(
        &self,
        name: &str,
        signature: &Signature,
        equation: &Equation,
    ) -> Result<CheckedEquation, Error> {
        let pos = equation.pos;
        let actual = match &equation.lhs {
            Expr::App(head, args) if head == name => args.as_slice(),
            Expr::Name(head) if head == name => &[],
            _ => return Err(pos.error(format!("equation must define `{name}`"))),
        };
        if actual.len() != signature.inputs.len() {
            return Err(pos.error(format!(
                "equation for `{name}` expects {} arguments, got {}",
                signature.inputs.len(),
                actual.len()
            )));
        }
        let mut locals = Locals::new();
        let mut arguments = Vec::new();
        let mut descent = None;
        let mut constructor_name = None;
        let mut unchanged = vec![None; actual.len()];
        for (index, (expr, sort)) in actual.iter().zip(&signature.inputs).enumerate() {
            let constructors = self.constructors(sort).unwrap_or(&[]);
            let constructor = match expr {
                Expr::App(symbol, fields) => {
                    let constructor = constructors
                        .iter()
                        .find(|item| &item.name == symbol)
                        .ok_or_else(|| {
                            pos.error(format!("`{symbol}` is not a constructor of `{sort}`"))
                        })?;
                    Some((constructor, fields.as_slice()))
                }
                Expr::Name(symbol) => constructors
                    .iter()
                    .find(|item| &item.name == symbol)
                    .map(|ctor| (ctor, &[][..])),
                _ => return Err(pos.error("equations match variables and constructor patterns")),
            };
            if let Some((constructor, fields)) = constructor {
                if descent.is_some() {
                    return Err(pos.error("equations may match only one constructor argument"));
                }
                if fields.len() != constructor.fields.len() {
                    return Err(pos.error(format!(
                        "constructor `{}` expects {} fields, got {}",
                        constructor.name,
                        constructor.fields.len(),
                        fields.len()
                    )));
                }
                let mut names = Vec::new();
                let mut recursive_children = BTreeSet::new();
                for (field, field_sort) in fields.iter().zip(&constructor.fields) {
                    let Expr::Name(field) = field else {
                        return Err(pos.error("constructor patterns require named fields"));
                    };
                    self.bind(&mut locals, field, field_sort, pos)?;
                    if field_sort == sort {
                        recursive_children.insert(field.as_str());
                    }
                    names.push(field.clone());
                }
                constructor_name = Some(constructor.name.clone());
                descent = Some((index, recursive_children));
                arguments.push(Pattern::Constructor {
                    name: constructor.name.clone(),
                    fields: names,
                });
            } else {
                let Expr::Name(local) = expr else {
                    unreachable!("an applied left-hand argument was checked as a constructor");
                };
                self.bind(&mut locals, local, sort, pos)?;
                unchanged[index] = Some(local.clone());
                arguments.push(Pattern::Variable(local.clone()));
            }
        }
        let rhs = self.lower(&equation.rhs, &locals, pos)?;
        expect_sort(&rhs, &signature.output, pos)?;
        let descent = descent.map(|(index, children)| Descent {
            index,
            children,
            unchanged,
        });
        rhs.check_recursion(name, descent.as_ref(), pos)?;
        Ok(CheckedEquation {
            pos,
            index: descent.as_ref().map(|d| d.index),
            constructor: constructor_name,
            clause: Clause { arguments, rhs },
        })
    }

    pub fn norm(&self, t: &Term, pos: Pos) -> Result<Term, Error> {
        Normalizer {
            env: self,
            remaining: REDUCTION_STEPS,
            pos,
        }
        .reduce(t, 0)
    }
}

struct CheckedEquation {
    pos: Pos,
    index: Option<usize>,
    constructor: Option<String>,
    clause: Clause,
}

impl Clause {
    fn substitute(&self, values: &[Term]) -> Term {
        let mut replacements = BTreeMap::new();
        for (pattern, value) in self.arguments.iter().zip(values) {
            match pattern {
                Pattern::Variable(name) => {
                    replacements.insert(name.clone(), value.clone());
                }
                Pattern::Constructor { name, fields } => {
                    let (symbol, args) =
                        value.as_app().expect("known constructor during reduction");
                    debug_assert_eq!(symbol, name);
                    debug_assert_eq!(args.len(), fields.len());
                    for (field, value) in fields.iter().zip(args) {
                        replacements.insert(field.clone(), value.clone());
                    }
                }
            }
        }
        self.rhs.subst(&replacements)
    }
}

struct Normalizer<'a> {
    env: &'a Env,
    remaining: usize,
    pos: Pos,
}

impl Normalizer<'_> {
    fn reduce(&mut self, term: &Term, depth: usize) -> Result<Term, Error> {
        if self.remaining == 0 || depth >= EXPRESSION_DEPTH {
            return Err(self.pos.error("definitional normalization limit exceeded"));
        }
        self.remaining -= 1;
        let next = depth + 1;
        let kind = match term.kind() {
            Kind::App(name, args) => {
                let values = args
                    .iter()
                    .map(|arg| self.reduce(arg, next))
                    .collect::<Result<Vec<_>, _>>()?;
                if let Some(definition) = self.env.definitions.get(name) {
                    let clause = match definition {
                        Definition::Plain(clause) => Some(clause),
                        Definition::Structural { argument, clauses } => values[*argument]
                            .as_app()
                            .and_then(|(ctor, _)| clauses.get(ctor)),
                    };
                    if let Some(clause) = clause {
                        return self.reduce(&clause.substitute(&values), next);
                    }
                }
                Kind::App(name.clone(), values)
            }
            Kind::Eq(a, b) => Kind::Eq(self.reduce(a, next)?, self.reduce(b, next)?),
            Kind::Or(a, b) => Kind::Or(self.reduce(a, next)?, self.reduce(b, next)?),
            Kind::Imp(a, b) => Kind::Imp(self.reduce(a, next)?, self.reduce(b, next)?),
            Kind::Forall(sort, body) => Kind::Forall(sort.clone(), self.reduce(body, next)?),
            _ => return Ok(term.clone()),
        };
        Ok(term.with_kind(kind))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const POS: Pos = Pos { line: 1, column: 1 };

    fn declaration(name: &str, kind: DeclKind) -> Decl {
        Decl {
            pos: POS,
            name: name.into(),
            kind,
        }
    }

    fn add(env: &mut Env, name: &str, kind: DeclKind) {
        env.declare(&declaration(name, kind)).unwrap();
    }

    fn param(name: &str, sort: &str) -> Param {
        Param {
            name: name.into(),
            sort: sort.into(),
        }
    }

    fn name(value: &str) -> Expr {
        Expr::Name(value.into())
    }

    fn app(symbol: &str, args: Vec<Expr>) -> Expr {
        Expr::App(symbol.into(), args)
    }

    fn eq(left: Expr, right: Expr) -> Expr {
        Expr::Eq(Box::new(left), Box::new(right))
    }

    fn all(symbol: &str, body: Expr) -> Expr {
        Expr::Forall(param(symbol, "A"), Box::new(body))
    }

    fn equation(lhs: Expr, rhs: Expr) -> Equation {
        Equation { pos: POS, lhs, rhs }
    }

    fn constructor(name: &str, fields: &[&str]) -> Constructor {
        Constructor {
            name: name.into(),
            fields: fields.iter().map(|field| (*field).into()).collect(),
        }
    }

    fn sorts() -> Env {
        let mut env = Env::default();
        add(&mut env, "A", DeclKind::Sort);
        add(&mut env, "B", DeclKind::Sort);
        env
    }

    fn tree() -> Env {
        let mut env = sorts();
        add(
            &mut env,
            "Tree",
            DeclKind::Data(vec![
                constructor("Leaf", &["A"]),
                constructor("Fork", &["Tree", "Tree"]),
            ]),
        );
        add(
            &mut env,
            "join",
            DeclKind::Function(vec!["A".into(), "A".into()], "A".into()),
        );
        env
    }

    #[test]
    fn lowering_checks_arity_sorts_and_shadowing() {
        let mut env = sorts();
        add(
            &mut env,
            "p",
            DeclKind::Function(vec!["A".into()], BOOL.into()),
        );
        let locals = Locals::from([("x".into(), "B".into())]);
        assert!(
            env.lower(&app("p", vec![name("x")]), &locals, POS)
                .unwrap_err()
                .message
                .contains("expected sort `A`")
        );
        assert!(
            env.lower(&name("p"), &locals, POS)
                .unwrap_err()
                .message
                .contains("expects 1 arguments")
        );
        assert!(
            env.lower(&all("x", Expr::False), &locals, POS)
                .unwrap_err()
                .message
                .contains("shadows a local")
        );
    }

    #[test]
    fn quantified_equality_ignores_binder_names_and_opening_is_capture_free() {
        let env = sorts();
        let locals = Locals::from([("y".into(), "A".into())]);
        let original = all("x", all("y", eq(name("x"), name("y"))));
        let renamed = all("a", all("b", eq(name("a"), name("b"))));
        let universal = env.lower(&original, &Locals::new(), POS).unwrap();
        assert_eq!(universal, env.lower(&renamed, &Locals::new(), POS).unwrap());
        let value = env.lower(&name("y"), &locals, POS).unwrap();
        let opened = universal.instantiate(&value);
        let expected = env
            .lower(&all("z", eq(name("y"), name("z"))), &locals, POS)
            .unwrap();
        assert_eq!(opened, expected);
        assert!(opened.contains_local("y"));
        assert_eq!(opened.to_string(), "(forall v0: A. (y = v0))");
    }

    #[test]
    fn abstraction_and_simultaneous_substitution_preserve_free_locals() {
        let env = sorts();
        let locals = Locals::from([("x".into(), "A".into()), ("v0".into(), "A".into())]);
        let term = env.lower(&eq(name("x"), name("v0")), &locals, POS).unwrap();
        let x = env.lower(&name("x"), &locals, POS).unwrap();
        let v = env.lower(&name("v0"), &locals, POS).unwrap();
        let rewritten = term.subst(&BTreeMap::from([
            ("x".into(), v.clone()),
            ("v0".into(), x.clone()),
        ]));
        assert_eq!(rewritten, Term::eq(v, x));
        let quantified = Term::forall(&param("x", "A"), rewritten);
        assert_eq!(quantified.to_string(), "(forall v1: A. (v0 = v1))");
    }

    #[test]
    fn unfolding_below_a_binder_shifts_definition_arguments() {
        let mut env = sorts();
        add(
            &mut env,
            "sees",
            DeclKind::Def(
                vec![param("x", "A")],
                BOOL.into(),
                vec![equation(
                    app("sees", vec![name("x")]),
                    all("q", eq(name("x"), name("q"))),
                )],
            ),
        );
        let expr = all("outer", app("sees", vec![name("outer")]));
        let actual = env
            .norm(&env.lower(&expr, &Locals::new(), POS).unwrap(), POS)
            .unwrap();
        let expected = all("outer", all("inner", eq(name("outer"), name("inner"))));
        assert_eq!(actual, env.lower(&expected, &Locals::new(), POS).unwrap());
    }

    fn evaluate_definition(base: Expr, recursive: Expr) -> Decl {
        declaration(
            "evaluate",
            DeclKind::Def(
                vec![param("tree", "Tree"), param("state", "A")],
                "A".into(),
                vec![
                    equation(
                        app(
                            "evaluate",
                            vec![app("Leaf", vec![name("value")]), name("s")],
                        ),
                        base,
                    ),
                    equation(
                        app(
                            "evaluate",
                            vec![app("Fork", vec![name("left"), name("right")]), name("s")],
                        ),
                        recursive,
                    ),
                ],
            ),
        )
    }

    #[test]
    fn exhaustive_structural_definition_reduces_and_preserves_stuck_calls() {
        let mut env = tree();
        env.declare(&evaluate_definition(
            name("value"),
            app(
                "join",
                vec![
                    app("evaluate", vec![name("left"), name("s")]),
                    app("evaluate", vec![name("right"), name("s")]),
                ],
            ),
        ))
        .unwrap();
        let locals = Locals::from([
            ("n".into(), "A".into()),
            ("m".into(), "A".into()),
            ("tree".into(), "Tree".into()),
        ]);
        let expr = app(
            "evaluate",
            vec![
                app(
                    "Fork",
                    vec![app("Leaf", vec![name("n")]), app("Leaf", vec![name("m")])],
                ),
                name("n"),
            ],
        );
        let actual = env
            .norm(&env.lower(&expr, &locals, POS).unwrap(), POS)
            .unwrap();
        assert_eq!(actual.to_string(), "join(n, m)");
        let stuck = env
            .lower(
                &app("evaluate", vec![name("tree"), name("n")]),
                &locals,
                POS,
            )
            .unwrap();
        assert_eq!(env.norm(&stuck, POS).unwrap(), stuck);
    }

    #[test]
    fn definitions_reject_non_decreasing_calls_and_changed_arguments() {
        let mut env = tree();
        let reconstruct = app("Fork", vec![name("left"), name("right")]);
        let same =
            evaluate_definition(name("value"), app("evaluate", vec![reconstruct, name("s")]));
        assert!(
            env.declare(&same)
                .unwrap_err()
                .message
                .contains("immediate recursive child")
        );
        assert!(!env.known("evaluate"));
        let changes = evaluate_definition(
            name("value"),
            app(
                "evaluate",
                vec![name("left"), app("join", vec![name("s"), name("s")])],
            ),
        );
        assert!(
            env.declare(&changes)
                .unwrap_err()
                .message
                .contains("changes nonstructural argument 2")
        );
        assert!(!env.known("evaluate"));
    }

    #[test]
    fn rejects_incomplete_definitions_and_empty_datatypes_without_mutations() {
        let mut env = tree();
        let decl = declaration("Void", DeclKind::Data(vec![constructor("Loop", &["Void"])]));
        assert!(
            env.declare(&decl)
                .unwrap_err()
                .message
                .contains("no recursive fields")
        );
        assert!(!env.known("Void"));
        assert!(!env.known("Loop"));
        let mut definition = evaluate_definition(name("value"), name("s"));
        let DeclKind::Def(_, _, equations) = &mut definition.kind else {
            panic!()
        };
        equations.pop();
        assert!(
            env.declare(&definition)
                .unwrap_err()
                .message
                .contains("missing a case for `Fork`")
        );
        assert!(!env.known("evaluate"));
    }
}
