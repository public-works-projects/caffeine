use super::{Clause, Definition, Env, Pattern};
use crate::core::{EXPRESSION_DEPTH, Kind, Term};
use std::collections::BTreeMap;

const UNFOLD_STEPS: usize = 4096;
const VISIT_LIMIT: usize = 500_000;

pub(crate) struct Unfolder<'a> {
    env: &'a Env,
    remaining: usize,
    visits: usize,
}

type Result<T> = std::result::Result<T, &'static str>;

impl Env {
    pub(crate) fn unfolder(&self) -> Unfolder<'_> {
        Unfolder {
            env: self,
            remaining: UNFOLD_STEPS,
            visits: VISIT_LIMIT,
        }
    }
}

impl Unfolder<'_> {
    // KER-CONV and CLOSE-UNFOLD. Select the leftmost outermost enabled
    // equation, then restart on the result. No additional rewrite rules.
    pub(crate) fn reduce(&mut self, term: &Term, mut step: impl FnMut(&Term)) -> Result<Term> {
        let mut cursor = term.clone();
        while let Some(next) = self.rewrite(&cursor, 0)? {
            // Bound printing and reification as well as the search for the next redex.
            if !next.fits(0, &mut self.visits) {
                return Err("unfolded expression size or depth limit exceeded");
            }
            step(&next);
            cursor = next;
        }
        Ok(cursor)
    }

    fn rewrite(&mut self, term: &Term, depth: usize) -> Result<Option<Term>> {
        if self.visits == 0 || depth >= EXPRESSION_DEPTH {
            return Err("definition unfolding traversal limit exceeded");
        }
        self.visits -= 1;
        if let Some((name, args)) = term.as_app()
            && let Some(definition) = self.env.definitions.get(name)
            && let Some(clause) = match definition {
                Definition::Plain(clause) => Some(clause),
                Definition::Structural { argument, clauses } => args[*argument]
                    .as_app()
                    .and_then(|(constructor, _)| clauses.get(constructor)),
            }
        {
            if self.remaining == 0 {
                return Err("definition unfolding limit exceeded (4096 steps)");
            }
            self.remaining -= 1;
            return Ok(Some(clause.substitute(args)));
        }
        self.rewrite_child(term, depth + 1)
    }

    fn rewrite_child(&mut self, term: &Term, depth: usize) -> Result<Option<Term>> {
        let changed = match term.kind() {
            Kind::App(name, args) => {
                let mut replacement = None;
                for (i, arg) in args.iter().enumerate() {
                    if let Some(next) = self.rewrite(arg, depth)? {
                        let mut new_args = args.clone();
                        new_args[i] = next;
                        replacement = Some(Kind::App(name.clone(), new_args));
                        break;
                    }
                }
                replacement
            }
            Kind::Forall(sort, body) => self
                .rewrite(body, depth)?
                .map(|next| Kind::Forall(sort.clone(), next)),
            Kind::Eq(a, b) => self.rewrite_pair(a, b, depth, Kind::Eq)?,
            Kind::Or(a, b) => self.rewrite_pair(a, b, depth, Kind::Or)?,
            Kind::Imp(a, b) => self.rewrite_pair(a, b, depth, Kind::Imp)?,
            _ => None,
        };
        Ok(changed.map(|kind| term.with_kind(kind)))
    }

    fn rewrite_pair(
        &mut self,
        a: &Term,
        b: &Term,
        depth: usize,
        build: impl Fn(Term, Term) -> Kind,
    ) -> Result<Option<Kind>> {
        if let Some(next) = self.rewrite(a, depth)? {
            return Ok(Some(build(next, b.clone())));
        }
        Ok(self.rewrite(b, depth)?.map(|next| build(a.clone(), next)))
    }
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
