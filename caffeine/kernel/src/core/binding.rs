use super::{BOOL, EXPRESSION_DEPTH, Kind, Term};
use crate::syntax::Param;
use std::collections::BTreeMap;
use std::sync::Arc;

mod indices;
use indices::{Opening, open_index, shift_index};

#[cfg(test)]
mod tests;

impl Term {
    pub(crate) fn fits(&self, depth: usize, remaining: &mut usize) -> bool {
        if *remaining == 0 || depth >= EXPRESSION_DEPTH {
            return false;
        }
        *remaining -= 1;
        let next = depth + 1;
        match self.kind() {
            Kind::App(_, args) => args.iter().all(|term| term.fits(next, remaining)),
            Kind::Eq(a, b) | Kind::Or(a, b) | Kind::Imp(a, b) => {
                a.fits(next, remaining) && b.fits(next, remaining)
            }
            Kind::Forall(_, body) => body.fits(next, remaining),
            _ => true,
        }
    }

    pub(crate) fn has_quantifier(&self) -> bool {
        match self.kind() {
            Kind::Forall(..) => true,
            Kind::App(_, args) => args.iter().any(Term::has_quantifier),
            Kind::Eq(a, b) | Kind::Or(a, b) | Kind::Imp(a, b) => {
                a.has_quantifier() || b.has_quantifier()
            }
            _ => false,
        }
    }

    pub(crate) fn disj(left: Term, right: Term) -> Term {
        assert_eq!(left.sort(), BOOL);
        assert_eq!(right.sort(), BOOL);
        Self::new(BOOL, Kind::Or(left, right))
    }

    pub(crate) fn negate(term: Term) -> Term {
        Self::imp(term, Self::new(BOOL, Kind::False))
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
            Kind::Bound(index) => {
                shift_index(*index, depth, 1).map(|i| t.with_kind(Kind::Bound(i)))
            }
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
            Kind::Bound(index) => match open_index(*index, depth) {
                Opening::Keep => None,
                Opening::Replace => Some(value.shift(depth)),
                Opening::Reindex(i) => Some(t.with_kind(Kind::Bound(i))),
            },
            _ => None,
        })
    }

    fn shift(&self, amount: usize) -> Term {
        if amount == 0 {
            return self.clone();
        }
        self.visit(0, &mut |t, depth| match t.kind() {
            Kind::Bound(index) => {
                shift_index(*index, depth, amount).map(|i| t.with_kind(Kind::Bound(i)))
            }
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
}
