use caffeine_kernel::syntax::{
    Constructor, Decl, DeclKind, Equation, Error, Param, Proof, ProofKind,
};

use super::{Kind, Parser};

impl Parser<'_> {
    pub(super) fn declaration(&mut self) -> Result<Decl, Error> {
        let pos = self.pos();
        let indent = self.current().indent;
        let kind = self.current().kind;
        if kind == Kind::Word("theorem") {
            return self.theorem();
        }
        let Kind::Word(
            keyword @ ("sort" | "constant" | "function" | "predicate" | "data" | "def" | "rule"),
        ) = kind
        else {
            return self.snapshot();
        };
        self.bump();
        self.require_continuation(indent)?;
        let name = self.name("a declaration name")?;
        if keyword != "sort" {
            self.require_continuation(indent)?;
        }
        let kind = match keyword {
            "sort" => DeclKind::Sort,
            "constant" => {
                self.expect(Kind::Symbol(":"), "`:` after constant name")?;
                self.require_continuation(indent)?;
                DeclKind::Function(Vec::new(), self.sort()?)
            }
            "function" | "predicate" => self.signature(keyword, indent)?,
            "data" => self.datatype(indent)?,
            "def" => self.definition(indent)?,
            "rule" => {
                let rule = self.rule_body(pos, indent)?;
                self.add_triggers(name.clone(), &rule.params, &rule.annotations)?;
                DeclKind::Axiom(rule.params, rule.body.expr)
            }
            _ => unreachable!("declaration keyword checked"),
        };
        self.statement_break(indent)?;
        Ok(Decl { pos, name, kind })
    }

    fn signature(&mut self, keyword: &str, indent: usize) -> Result<DeclKind, Error> {
        let inputs = self.arguments(Self::sort)?;
        let output = if keyword == "function" {
            self.require_continuation(indent)?;
            self.expect(Kind::Symbol("->"), "`->` after function input sorts")?;
            self.require_continuation(indent)?;
            self.sort()?
        } else {
            "Bool".into()
        };
        Ok(DeclKind::Function(inputs, output))
    }

    fn datatype(&mut self, indent: usize) -> Result<DeclKind, Error> {
        self.expect(Kind::Symbol("="), "`=` after datatype name")?;
        let mut constructors = Vec::new();
        loop {
            self.require_continuation(indent)?;
            let name = self.name("a constructor name")?;
            let fields = if self.at(Kind::Symbol("(")) && self.continuing(indent) {
                self.arguments(Self::datatype_field)?
            } else {
                Vec::new()
            };
            constructors.push(Constructor { name, fields });
            if !self.continuing(indent) || !self.eat(Kind::Symbol("|")) {
                break;
            }
        }
        Ok(DeclKind::Data(constructors))
    }

    fn datatype_field(&mut self) -> Result<String, Error> {
        // The verified snapshot keeps selector spellings in its source text.
        // The ordinary declaration still supplies the constructor field sorts.
        if self.snapshot_preamble
            && self
                .tokens
                .get(self.index + 1)
                .is_some_and(|next| next.kind == Kind::Symbol(":"))
        {
            self.name("a snapshot selector name")?;
            self.bump();
        }
        self.sort()
    }

    fn definition(&mut self, header: usize) -> Result<DeclKind, Error> {
        let params = self.arguments(Self::param)?;
        self.require_continuation(header)?;
        self.expect(Kind::Symbol("->"), "`->` after definition parameters")?;
        self.require_continuation(header)?;
        let output = self.sort()?;
        self.require_continuation(header)?;
        self.expect(Kind::Symbol("{"), "`{` before definition equations")?;
        let mut equations = Vec::new();
        loop {
            let pos = self.pos();
            let indent = self.current().indent;
            let lhs = self.application(indent)?;
            self.require_continuation(indent)?;
            self.expect(Kind::Symbol("="), "`=` in defining equation")?;
            let rhs = self.expr(indent)?;
            equations.push(Equation { pos, lhs, rhs });
            self.statement_break(indent)?;
            if self.eat(Kind::Symbol("}")) {
                break;
            }
        }
        Ok(DeclKind::Def(params, output, equations))
    }

    fn theorem(&mut self) -> Result<Decl, Error> {
        let start = self.bump();
        self.require_continuation(start.indent)?;
        let name = if matches!(self.current().kind, Kind::Symbol("{" | "(")) {
            self.anonymous()
        } else {
            self.name("a theorem name or `{`")?
        };
        self.require_continuation(start.indent)?;
        let mut params = if self.at(Kind::Symbol("(")) {
            self.arguments(Self::param)?
        } else {
            Vec::new()
        };
        self.require_continuation(start.indent)?;
        self.expect(Kind::Symbol("{"), "`{` before theorem contents")?;
        self.local_constants(&mut params)?;
        let requires = self.facts(&name)?;
        let show = self.current();
        self.expect(Kind::Word("show"), "`show` before the theorem goal")?;
        let goal = self.expr(show.indent)?;
        let proof = self.theorem_proof(&name, &params, &requires, show)?;
        self.expect(Kind::Symbol("}"), "`}` after theorem proof")?;
        self.statement_break(start.indent)?;
        Ok(Decl {
            pos: start.pos,
            name,
            kind: DeclKind::Theorem {
                params,
                requires,
                goal,
                proof,
            },
        })
    }

    pub(super) fn local_constants(&mut self, params: &mut Vec<Param>) -> Result<(), Error> {
        while self.at(Kind::Word("constant")) {
            let indent = self.bump().indent;
            params.push(self.param_on(indent)?);
            self.statement_break(indent)?;
        }
        Ok(())
    }

    fn snapshot(&mut self) -> Result<Decl, Error> {
        // The replay archive also supplies flat snapshots ending in `show false`.
        let pos = self.pos();
        let name = self.anonymous();
        let requires = self.facts(&name)?;
        let indent = self.current().indent;
        self.expect(Kind::Word("show"), "`show` to end the snapshot")?;
        let goal = self.expr(indent)?;
        if !self.at(Kind::End) {
            return Err(self.expected("end of snapshot"));
        }
        Ok(Decl {
            pos,
            name,
            kind: DeclKind::Theorem {
                params: Vec::new(),
                requires,
                goal,
                proof: Proof {
                    pos: self.pos(),
                    kind: ProofKind::Close {
                        arithmetic: vec![],
                        uses: Vec::new(),
                        complete: false,
                    },
                },
            },
        })
    }

    fn anonymous(&self) -> String {
        format!("$theorem.{}", self.document.decls.len())
    }
}
