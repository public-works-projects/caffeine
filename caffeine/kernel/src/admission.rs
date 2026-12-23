use crate::core::Term;
use crate::syntax::{Decl, DeclKind, ProofKind};
use crate::{CheckResult, Fact, Names, Report, Result, Theory, close, replay};

impl Theory {
    fn check_declaration_names(&self, d: &Decl) -> Result<()> {
        if self.known(&d.name) {
            return Err(d.pos.error(format!("duplicate declaration '{}'", d.name)));
        }
        if let DeclKind::Data(constructors) = &d.kind
            && let Some(c) = constructors
                .iter()
                .find(|c| self.facts.contains_key(&c.name))
        {
            return Err(d.pos.error(format!("duplicate declaration '{}'", c.name)));
        }
        Ok(())
    }

    fn declare(&mut self, d: &Decl) -> CheckResult<Option<Report>> {
        self.check_declaration_names(d)?;
        let fact = match &d.kind {
            DeclKind::Axiom(params, formula) => {
                let locals = self.context(params, d.pos)?;
                let body = self.formula(formula, &locals, d.pos)?;
                Fact {
                    sort_params: d.sort_params.clone(),
                    statement: close(params, body, d.pos)?,
                    premises: None,
                }
            }
            DeclKind::Theorem {
                params,
                requires,
                goal,
                proof,
            } => {
                // The owner treats a todo as a visible assumption, just like a postulate.
                if matches!(proof.kind, ProofKind::Todo) {
                    let statement = replay::assumption(self, d, params, requires, goal)?;
                    self.facts.insert(
                        d.name.clone(),
                        Fact {
                            sort_params: d.sort_params.clone(),
                            statement,
                            premises: None,
                        },
                    );
                    return Ok(None);
                }
                // The current theorem is deliberately absent until its proof checks.
                let checked = replay::check(self, d, params, requires, goal, proof)?;
                return Ok(Some(self.remember_checked(d, checked)));
            }
            _ => {
                let generated = self.env.declare(d, |name| self.facts.contains_key(name))?;
                if !generated.is_empty() {
                    self.remember_definition(d.name.clone(), generated);
                }
                return Ok(None);
            }
        };
        self.facts.insert(d.name.clone(), fact);
        Ok(None)
    }

    pub(crate) fn declare_group(&mut self, group: &[Decl]) -> CheckResult<Option<Report>> {
        if matches!(group[0].kind, DeclKind::Def(..)) {
            let definitions = self
                .env
                .declare_defs(group, |name| self.facts.contains_key(name))?;
            debug_assert_eq!(definitions.len(), group.len());
            for (decl, facts) in group.iter().zip(definitions) {
                self.remember_definition(decl.name.clone(), facts);
            }
            return Ok(None);
        }
        if let [decl] = group {
            return self.declare(decl);
        }
        self.env
            .declare_datatypes(group, |name| self.facts.contains_key(name))?;
        Ok(None)
    }

    pub(crate) fn remember_checked(&mut self, decl: &Decl, checked: replay::Checked) -> Report {
        let reserved = self.reporting_names(&decl.name);
        let (axioms, dependencies) = self.dependencies(&checked.direct, &reserved);
        let report = Report {
            name: decl.name.clone(),
            statement: crate::statement_text(&checked.statement, &decl.sort_params, &reserved),
            direct: checked.direct.iter().cloned().collect(),
            axioms,
            dependencies,
            obligations: checked.obligations,
        };
        self.facts.insert(
            decl.name.clone(),
            Fact {
                sort_params: decl.sort_params.clone(),
                statement: checked.statement,
                premises: Some(checked.direct),
            },
        );
        report
    }

    fn remember_definition(&mut self, name: String, generated: Vec<(String, Term)>) {
        self.definitions.insert(
            name,
            generated.iter().map(|(label, _)| label.clone()).collect(),
        );
        self.facts
            .extend(generated.into_iter().map(|(label, statement)| {
                // Admitted definition equations are verified facts with no axiom premises.
                (
                    label,
                    Fact {
                        sort_params: Vec::new(),
                        statement,
                        premises: Some(Names::new()),
                    },
                )
            }));
    }
}
