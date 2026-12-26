//! A file with data types or definitions, or a proof that cites something
//! further down, is read twice: first what it declares, in any
//! order, then each proof from top to bottom. What the declarations say is
//! read here, not whether it holds.
use super::*;
use crate::guard::Guard;
use caffeine_language::forms::{Form, Forms};
use std::rc::Rc;

impl<'a> Program<'a> {
    /// Read all declarations. The places of the proofs are left. The end is
    /// where nobody can say what comes next.
    pub(super) fn declarations(&mut self, p: &mut Reader<'a>) -> Result<Vec<usize>> {
        let mut places = BTreeMap::<_, Vec<usize>>::new();
        while !p.current().is_empty() {
            let at = p.place();
            let Ok(kind) = p.skip_item() else {
                // The proofs above it have their answers first.
                p.go(at);
                self.unread = Some((at, p.names_below()));
                break;
            };
            places.entry(kind).or_default().push(at);
        }
        let end = p.place();
        let mut of = |kind| places.remove(kind).unwrap_or_default();
        let (sorts, data) = (of("sort"), of("data"));
        let (symbols, specs) = (of("symbol"), of("spec"));
        let (postulates, proofs, defs) = (of("postulate"), of("proof"), of("def"));
        for at in sorts {
            let start = p.go(at);
            self.signature(p, start)?;
        }
        for &at in &data {
            let start = p.go(at);
            p.expect("data")?;
            let name = p.name()?;
            self.book.signature.sort(name, p.through(start))?;
            self.declarations.push(("data", name));
        }
        let mut parts = vec![];
        let mut forms = Forms::default();
        let mut kinds = BTreeMap::new();
        for at in data {
            let start = p.go(at);
            let kind = self.data(p, &mut forms, &mut parts)?;
            kinds.insert(kind, p.through(start));
        }
        if let [first, ..] = forms.without_first()[..] {
            let names = forms.without_first().join(", ");
            return fail(
                "invalid",
                kinds[first].clone(),
                format!(
                    "{names}: there is no way to build a first one. Every form needs one already"
                ),
            );
        }
        let forms = Rc::new(forms);
        self.book.signature.forms = Rc::clone(&forms);
        p.forms = forms;
        for at in symbols {
            let start = p.go(at);
            self.signature(p, start)?;
        }
        let mut heads = vec![];
        for at in defs {
            p.go(at);
            heads.push(self.definition_head(p)?);
        }
        for at in specs.into_iter().chain(postulates) {
            let start = p.go(at);
            self.statement(p, start)?;
        }
        for (name, span) in parts {
            if self.book.signature.taken(name) {
                return fail(
                    "invalid",
                    span,
                    format!("The part `{name}` has the name of another declaration. Rename one."),
                );
            }
        }
        self.definitions(p, heads)?;
        p.go(end);
        Ok(proofs)
    }

    // One type with its forms, after the names of all types are known.
    fn data(
        &mut self,
        p: &mut Reader<'a>,
        forms: &mut Forms<'a>,
        parts: &mut Vec<(&'a str, Span)>,
    ) -> Result<&'a str> {
        p.expect("data")?;
        let kind = p.name()?;
        forms.declare(kind);
        p.expect("{")?;
        while !p.eat("}") {
            let start = p.here().start;
            let name = p.name()?;
            let mut own = Vec::<(&str, &str)>::new();
            if p.current() == "(" {
                p.list(|p| {
                    let part = p.parameter()?;
                    let message = if part.name == "_" {
                        "Give this part a name".to_owned()
                    } else if own.iter().any(|old| old.0 == part.name) {
                        format!("Two parts of `{name}` have the name `{}`", part.name)
                    } else if forms
                        .part(kind, part.name)
                        .is_some_and(|sort| sort != part.sort)
                    {
                        format!(
                            "In {kind} the part `{}` already has another type. Rename one of them.",
                            part.name
                        )
                    } else {
                        parts.push((part.name, part.span));
                        own.push((part.name, part.sort));
                        return Ok(());
                    };
                    fail("invalid", part.span, message)
                })?;
            }
            let span = p.through(start);
            if name == "_" {
                return fail("invalid", span, "Give this form a name");
            }
            let inputs: Vec<_> = own.iter().map(|part| part.1).collect();
            p.heads.insert(name, inputs.len());
            let signature = &mut self.book.signature;
            signature.symbol(name, inputs, Some(kind), span)?;
            forms.add(Form {
                name,
                kind,
                parts: own,
            });
            if p.current() != "}" {
                p.expect(",")?;
            }
        }
        Ok(kind)
    }

    /// People read and trust a statement, so each part in it must be there.
    pub(super) fn guarded(&self, name: &str) -> Result<()> {
        let signature = &self.book.signature;
        if signature.forms.is_empty() {
            return Ok(());
        }
        let spec = &self.book.specs[name];
        let guard = Guard {
            signature,
            locals: &spec.params,
        };
        let Some(need) = guard.needs(&spec.statement).into_iter().next() else {
            return Ok(());
        };
        let (value, part) = (&need.value, need.part);
        let tests = need.tests();
        fail(
            "invalid",
            spec.statement_span.clone(),
            format!(
                "`{part}({value})` is there only if `{tests}`. Say so beside it, as in \
                 `{tests} implies ..`"
            ),
        )
    }
}
