use caffeine_kernel::syntax::{Constructor, Decl, DeclKind, Equation, Error};

use super::{Kind, Parser};

impl Parser<'_> {
    pub(super) fn declaration(&mut self) -> Result<Decl, Error> {
        let pos = self.pos();
        let keyword = match self.current() {
            Kind::Word(
                keyword
                @ ("sort" | "function" | "predicate" | "data" | "def" | "axiom" | "theorem"),
            ) => keyword,
            _ => return Err(self.expected("a declaration")),
        };
        self.index += 1;
        let name = self.name("a declaration name")?;
        let kind = match keyword {
            "sort" => DeclKind::Sort,
            "function" => {
                let arguments = self.sorts()?;
                self.expect(Kind::Arrow, "`->`")?;
                DeclKind::Function(arguments, self.name("a result sort")?)
            }
            "predicate" => DeclKind::Function(self.sorts()?, "Bool".to_owned()),
            "data" => self.data()?,
            "def" => self.definition()?,
            "axiom" => {
                let params = self.parens(Self::param)?;
                self.expect(Kind::OpenBrace, "`{`")?;
                let formula = self.expr()?;
                self.expect(Kind::CloseBrace, "`}` after the axiom formula")?;
                DeclKind::Axiom(params, formula)
            }
            "theorem" => self.theorem()?,
            _ => unreachable!("checked declaration keyword"),
        };
        Ok(Decl { pos, name, kind })
    }

    fn data(&mut self) -> Result<DeclKind, Error> {
        self.expect(Kind::Equal, "`=`")?;
        let mut constructors = Vec::new();
        loop {
            let name = self.name("a constructor name")?;
            let fields = if self.at(Kind::OpenParen) {
                self.sorts()?
            } else {
                Vec::new()
            };
            constructors.push(Constructor { name, fields });
            if !self.eat(Kind::Bar) {
                break;
            }
        }
        Ok(DeclKind::Data(constructors))
    }

    fn definition(&mut self) -> Result<DeclKind, Error> {
        let params = self.parens(Self::param)?;
        self.expect(Kind::Arrow, "`->`")?;
        let sort = self.name("a result sort")?;
        self.expect(Kind::OpenBrace, "`{`")?;
        let mut equations = Vec::new();
        loop {
            let pos = self.pos();
            let lhs = self.application("an equation left-hand side")?;
            self.expect(Kind::Equal, "`=` in the defining equation")?;
            let rhs = self.expr()?;
            equations.push(Equation { pos, lhs, rhs });
            if self.eat(Kind::CloseBrace) {
                break;
            }
            if self.at(Kind::End) {
                return Err(self.expected("`}` after the definition"));
            }
        }
        Ok(DeclKind::Def(params, sort, equations))
    }

    fn theorem(&mut self) -> Result<DeclKind, Error> {
        let params = self.parens(Self::param)?;
        let mut requires = Vec::new();
        if self.eat(Kind::Word("requires")) {
            loop {
                let name = self.name("a hypothesis name")?;
                self.expect(Kind::Colon, "`:` after the hypothesis name")?;
                requires.push((name, self.expr()?));
                if !self.eat(Kind::Comma) {
                    break;
                }
            }
        }
        self.expect(Kind::OpenBrace, "`{`")?;
        self.expect(Kind::Word("show"), "`show`")?;
        let goal = self.expr()?;
        let proof = if self.at_auto() {
            self.auto()?
        } else {
            let pos = self.pos();
            self.expect(Kind::Word("proof"), "`proof` or `auto`")?;
            self.proof_block(pos, true)?
        };
        self.expect(Kind::CloseBrace, "`}` after the theorem")?;
        Ok(DeclKind::Theorem {
            params,
            requires,
            goal,
            proof,
        })
    }
}
