//! [BlanchettePaskevich2013] Blanchette & Paskevich, TFF1 (2013),
//! §§2–3. Read explicit rank-one sort tuples.
//! Admission checks arities and binder scope separately.
use super::{Kind, Parser};
use caffeine_kernel::syntax::{Applied, Error};
use std::collections::BTreeSet;

impl Parser<'_> {
    pub(super) fn sort_binders(&mut self, indent: usize) -> Result<Vec<String>, Error> {
        if !self.at_sort_tuple(indent) {
            return Ok(Vec::new());
        }
        let mut seen = BTreeSet::new();
        self.sort_tuple(|p| {
            let pos = p.pos();
            let name = p.declared_name("a sort parameter name")?;
            if name == "Bool" {
                return Err(pos.error("`Bool` is a built-in sort"));
            }
            if !seen.insert(name.clone()) {
                return Err(pos.error(format!("duplicate sort parameter `{name}`")));
            }
            Ok(name)
        })
    }

    pub(super) fn applied_name(&mut self, label: &str, indent: usize) -> Result<String, Error> {
        let name = self.name(label)?;
        self.apply_sorts(name, indent, 0)
    }

    pub(super) fn sort(&mut self) -> Result<String, Error> {
        self.sort_on(self.current().indent)
    }

    pub(super) fn sort_on(&mut self, indent: usize) -> Result<String, Error> {
        self.read_sort(indent, 0)
    }

    fn read_sort(&mut self, indent: usize, depth: usize) -> Result<String, Error> {
        let token = self.current();
        let head = match token.kind {
            Kind::Word("Int") => {
                self.scalars.int_used = true;
                self.bump();
                "Int".into()
            }
            Kind::Word("Word") => {
                self.bump();
                self.document.builtin_sorts.insert(token.start);
                self.require_continuation(indent)?;
                self.expect(Kind::Symbol("["), "a width in brackets after Word")?;
                let Kind::Number(width) = self.current().kind else {
                    return Err(self.expected("an integer word width"));
                };
                if width.len() > 2
                    || caffeine_kernel::syntax::word::width(&format!("Word[{width}]")).is_none()
                {
                    return Err(self
                        .pos()
                        .error("expected a word width from 1 to 64 without leading zeroes"));
                }
                self.bump();
                self.expect(Kind::Symbol("]"), "a closing bracket after the word width")?;
                return Ok(format!("Word[{width}]"));
            }
            Kind::Word("Real") => {
                self.scalars.real_used = true;
                self.bump();
                "Real".into()
            }
            _ => self.name("a sort name")?,
        };
        if matches!(token.kind, Kind::Word("Bool" | "Int" | "Real")) {
            self.document.builtin_sorts.insert(token.start);
        }
        self.apply_sorts(head, indent, depth)
    }

    pub(super) fn at_sort_tuple(&self, indent: usize) -> bool {
        self.at(Kind::Symbol("[")) && self.continuing(indent)
    }

    fn apply_sorts(&mut self, head: String, indent: usize, depth: usize) -> Result<String, Error> {
        if !self.at_sort_tuple(indent) {
            return Ok(head);
        }
        if depth == Applied::MAX_DEPTH {
            return Err(self.pos().error(format!(
                "sort arguments exceed {} nested tuples",
                Applied::MAX_DEPTH
            )));
        }
        let args = self.sort_tuple(|p| p.read_sort(indent, depth + 1))?;
        Ok(Applied::key(&head, &args))
    }

    fn sort_tuple<T>(
        &mut self,
        element: impl FnMut(&mut Self) -> Result<T, Error>,
    ) -> Result<Vec<T>, Error> {
        self.expect(Kind::Symbol("["), "`[` before sort tuple")?;
        self.parens += 1;
        let elements = self.comma_list(0, element);
        self.parens -= 1;
        let elements = elements?;
        if elements.len() > Applied::MAX_ARITY {
            return Err(self.pos().error(format!(
                "at most {} entries in a sort tuple",
                Applied::MAX_ARITY
            )));
        }
        self.expect(Kind::Symbol("]"), "`]` after sort tuple")?;
        Ok(elements)
    }
}
