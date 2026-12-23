use caffeine_kernel::syntax::{Constructor, Decl, DeclKind, Equation, Error, Expr};

use super::{Kind, Parser};

impl Parser<'_> {
    pub(super) fn check_ordering_declaration(&self) -> Result<(), Error> {
        if let Kind::Word(name) = self.current().kind
            && caffeine_kernel::syntax::ordering::reserved(name)
        {
            return Err(self.pos().error(format!(
                "`{name}` is reserved for built-in Ordering. Rename this declaration."
            )));
        }
        Ok(())
    }

    pub(super) fn declaration(&mut self) -> Result<Decl, Error> {
        let pos = self.pos();
        let indent = self.current().indent;
        let Kind::Word(keyword @ ("sort" | "constant" | "function" | "predicate" | "data" | "def")) =
            self.current().kind
        else {
            return Err(self.expected("a declaration or named `spec`"));
        };
        self.bump();
        self.require_continuation(indent)?;
        if keyword == "sort" && self.at(Kind::Word("Real")) {
            return Err(self
                .pos()
                .error("`Real` is a built-in sort; remove this declaration or rename your sort"));
        }
        let name = self.declared_name("a declaration name")?;
        let sort_params = if matches!(keyword, "constant" | "function" | "predicate" | "data") {
            self.sort_binders(indent)?
        } else if self.at_sort_tuple(indent) {
            return Err(self
                .pos()
                .error(format!("`{keyword}` cannot bind sort parameters")));
        } else {
            Vec::new()
        };
        if keyword != "sort" {
            self.require_continuation(indent)?;
        }
        let kind = match keyword {
            "sort" => DeclKind::Sort,
            "constant" => {
                self.expect(Kind::Symbol(":"), "`:` after constant name")?;
                self.require_continuation(indent)?;
                DeclKind::Function(Vec::new(), self.sort_on(indent)?)
            }
            "function" | "predicate" => self.signature(keyword, indent)?,
            "data" => self.datatype(indent)?,
            "def" => self.definition(indent)?,
            _ => unreachable!("declaration keyword checked"),
        };
        self.statement_break(indent)?;
        Ok(Decl {
            pos,
            name,
            kind,
            sort_params,
        })
    }

    fn signature(&mut self, keyword: &str, indent: usize) -> Result<DeclKind, Error> {
        let inputs = self.arguments(Self::sort)?;
        let output = if keyword == "function" {
            self.require_continuation(indent)?;
            self.expect(Kind::Symbol("->"), "`->` after function input sorts")?;
            self.require_continuation(indent)?;
            self.sort_on(indent)?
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
            let name = self.declared_name("a constructor name")?;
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
            self.declared_name("a snapshot selector name")?;
            self.bump();
        }
        self.sort()
    }

    fn definition(&mut self, header: usize) -> Result<DeclKind, Error> {
        let params = self.arguments(Self::param)?;
        self.require_continuation(header)?;
        self.expect(Kind::Symbol("->"), "`->` after definition parameters")?;
        self.require_continuation(header)?;
        let output = self.sort_on(header)?;
        self.require_continuation(header)?;
        self.expect(Kind::Symbol("{"), "`{` before definition equations")?;
        let mut equations = Vec::new();
        loop {
            let pos = self.pos();
            let indent = self.current().indent;
            let begin = self.current();
            let lhs = self.application(indent)?;
            if matches!(&lhs, Expr::Name(head) | Expr::App(head, _) if head.contains('[')) {
                return Err(
                    pos.error("a defining equation cannot apply sort arguments to its head")
                );
            }
            self.require_continuation(indent)?;
            self.expect(Kind::Symbol("="), "`=` in defining equation")?;
            let rhs = self.expr(indent)?;
            self.record_statement(begin);
            equations.push(Equation { pos, lhs, rhs });
            self.statement_break(indent)?;
            if self.eat(Kind::Symbol("}")) {
                break;
            }
        }
        Ok(DeclKind::Def(params, output, equations))
    }
}
