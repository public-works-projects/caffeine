use caffeine_kernel::syntax::{Case, Error, Hint, Pos, Proof, ProofKind};

use super::{Kind, Parser};

impl Parser<'_> {
    pub(super) fn at_auto(&self) -> bool {
        matches!(self.current(), Kind::Word("auto" | "search"))
    }

    pub(super) fn auto(&mut self) -> Result<Proof, Error> {
        let pos = self.pos();
        let start = self.tokens[self.index].start;
        let hints = self.search_hints()?;
        let end = self.tokens[self.index].end;
        self.expect(Kind::Word("auto"), "`auto` after the search hints")?;
        Ok(Proof {
            pos,
            kind: ProofKind::Auto { start, end, hints },
        })
    }

    fn search_hints(&mut self) -> Result<Vec<Hint>, Error> {
        let mut hints = Vec::new();
        if self.eat(Kind::Word("search")) {
            self.expect(Kind::OpenBrace, "`{` before the search hints")?;
            while !self.eat(Kind::CloseBrace) {
                if self.eat(Kind::Word("trigger")) {
                    let lemma = self.name("a lemma name after `trigger`")?;
                    let params = self.parens(|p| p.name("a trigger parameter"))?;
                    self.expect(Kind::Word("on"), "`on` before the trigger pattern")?;
                    hints.push(Hint::Trigger {
                        lemma,
                        params,
                        pattern: self.expr()?,
                    });
                } else if self.eat(Kind::Word("use")) {
                    hints.extend(
                        self.names("a lemma name after `use`")?
                            .into_iter()
                            .map(Hint::Use),
                    );
                } else {
                    return Err(self.expected("`trigger`, `use`, or `}` in the search hints"));
                }
            }
        }
        Ok(hints)
    }

    pub(super) fn proof(&mut self) -> Result<Proof, Error> {
        self.nested(Self::proof_inner)
    }

    fn proof_inner(&mut self) -> Result<Proof, Error> {
        let pos = self.pos();
        let kind = if self.eat(Kind::Word("refl")) {
            ProofKind::Refl
        } else if self.eat(Kind::Word("orLeft")) {
            ProofKind::OrLeft(Box::new(self.single_proof_argument()?))
        } else if self.eat(Kind::Word("orRight")) {
            ProofKind::OrRight(Box::new(self.single_proof_argument()?))
        } else if self.eat(Kind::Word("fun")) {
            self.lambda()?
        } else if self.eat(Kind::Word("congr")) {
            self.congruence()?
        } else {
            let name = self.name("a proof expression")?;
            let mut groups = Vec::new();
            while self.at(Kind::OpenParen) {
                groups.push(self.parens(Self::proof)?);
            }
            ProofKind::Apply(name, groups)
        };
        Ok(Proof { pos, kind })
    }

    fn single_proof_argument(&mut self) -> Result<Proof, Error> {
        self.expect(Kind::OpenParen, "`(` before the proof argument")?;
        let proof = self.proof()?;
        self.expect(Kind::CloseParen, "`)` after the proof argument")?;
        Ok(proof)
    }

    fn lambda(&mut self) -> Result<ProofKind, Error> {
        let mut params = vec![self.name("a proof binder")?];
        while !self.eat(Kind::BranchArrow) {
            params.push(self.name("a proof binder or `=>`")?);
        }
        Ok(ProofKind::Fun(params, Box::new(self.proof()?)))
    }

    fn congruence(&mut self) -> Result<ProofKind, Error> {
        let function = self.name("a function name after `congr`")?;
        let slots = self.parens(|p| {
            if p.eat(Kind::Word("_")) {
                Ok(None)
            } else {
                p.expr().map(Some)
            }
        })?;
        let proofs = self.parens(Self::proof)?;
        Ok(ProofKind::Congr(function, slots, proofs))
    }

    pub(super) fn proof_block(&mut self, pos: Pos, theorem_level: bool) -> Result<Proof, Error> {
        self.expect(Kind::OpenBrace, "`{` before the proof")?;
        let mut bindings = Vec::new();
        while self.eat(Kind::Word("have")) {
            let name = self.name("a local proof name")?;
            self.expect(Kind::Equal, "`=` after a local proof name")?;
            bindings.push((name, self.proof()?));
        }
        let proof = self.conclusion(theorem_level && bindings.is_empty())?;
        self.expect(Kind::CloseBrace, "`}` after the proof")?;
        if bindings.is_empty() && matches!(proof.kind, ProofKind::Induction { .. }) {
            Ok(proof)
        } else {
            Ok(Proof {
                pos,
                kind: ProofKind::Block(bindings, Box::new(proof)),
            })
        }
    }

    fn conclusion(&mut self, allow_case_auto: bool) -> Result<Proof, Error> {
        let pos = self.pos();
        if self.eat(Kind::Word("exact")) {
            self.proof()
        } else if self.eat(Kind::Word("induction")) {
            self.nested(|parser| parser.induction(pos, allow_case_auto))
        } else if self.eat(Kind::Word("refl")) {
            Ok(Proof {
                pos,
                kind: ProofKind::Refl,
            })
        } else {
            Err(self.expected("`exact`, `refl`, or `induction`"))
        }
    }

    fn induction(&mut self, pos: Pos, allow_case_auto: bool) -> Result<Proof, Error> {
        let var = self.name("an induction parameter")?;
        let generalizing = if self.eat(Kind::Word("generalizing")) {
            self.names("a hypothesis to generalize")?
        } else {
            Vec::new()
        };
        self.expect(Kind::OpenBrace, "`{` before the induction cases")?;
        let mut cases = Vec::new();
        while !self.eat(Kind::CloseBrace) {
            cases.push(self.case(allow_case_auto)?);
        }
        Ok(Proof {
            pos,
            kind: ProofKind::Induction {
                var,
                generalizing,
                cases,
            },
        })
    }

    fn case(&mut self, allow_auto: bool) -> Result<Case, Error> {
        let pos = self.pos();
        let constructor = self.name("a constructor name or `}`")?;
        let fields = if self.at(Kind::OpenParen) {
            self.parens(|p| p.name("a field binder"))?
        } else {
            Vec::new()
        };
        let hypotheses = if self.eat(Kind::Word("with")) {
            self.names("an induction hypothesis name")?
        } else {
            Vec::new()
        };
        self.expect(Kind::BranchArrow, "`=>` after the case pattern")?;
        let proof = if self.at_auto() {
            if !allow_auto {
                return Err(self
                    .pos()
                    .error("an `auto` case must belong to the theorem's outer induction"));
            }
            self.auto()?
        } else if self.at(Kind::OpenBrace) {
            self.nested(|p| p.proof_block(p.pos(), false))?
        } else {
            self.conclusion(false)?
        };
        Ok(Case {
            pos,
            constructor,
            fields,
            hypotheses,
            proof,
        })
    }
}
