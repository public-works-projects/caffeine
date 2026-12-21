use caffeine_kernel::syntax::{
    Case, Constructor, Decl, DeclKind, Equation, Error, Expr, Hint, Param, Pos, Proof, ProofKind,
};

use crate::lexer::{Kind, Token, lex};

pub(super) fn parse(input: &str) -> Result<Vec<Decl>, Error> {
    let mut parser = Parser::new(input)?;
    let mut declarations = Vec::new();
    while !parser.at(Kind::End) {
        declarations.push(parser.declaration()?);
    }
    Ok(declarations)
}

/// Returns one complete proof expression and its spelling without outer trivia.
pub(super) fn proof_expression(input: &str) -> Result<(Proof, &str), Error> {
    let mut parser = Parser::new(input)?;
    let proof = parser.proof()?;
    if !parser.at(Kind::End) {
        return Err(parser.expected("the end of the replacement proof expression"));
    }
    let start = parser.tokens[0].start;
    let end = parser.tokens[parser.index - 1].end;
    Ok((proof, &input[start..end]))
}

struct Positions {
    offset: usize,
    pos: Pos,
}

impl Default for Positions {
    fn default() -> Self {
        Self {
            offset: 0,
            pos: Pos { line: 1, column: 1 },
        }
    }
}

impl Positions {
    fn advance(&mut self, input: &str, end: usize) -> Pos {
        for (relative_offset, ch) in input[self.offset..end].char_indices() {
            match ch {
                '\n' => {
                    self.pos.line += 1;
                    self.pos.column = 1;
                }
                '\r' if input.as_bytes().get(self.offset + relative_offset + 1) == Some(&b'\n') => {
                }
                '\r' => {
                    self.pos.line += 1;
                    self.pos.column = 1;
                }
                _ => self.pos.column += 1,
            }
        }
        self.offset = end;
        self.pos
    }
}

fn position(input: &str, offset: usize) -> Pos {
    Positions::default().advance(input, offset)
}

struct Parser<'a> {
    input: &'a str,
    tokens: Vec<Token<'a>>,
    positions: Vec<Pos>,
    index: usize,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn new(input: &'a str) -> Result<Self, Error> {
        let tokens = lex(input).map_err(|(offset, ch)| {
            position(input, offset).error(format!("unexpected character {ch:?}"))
        })?;
        let mut positions = Positions::default();
        Ok(Self {
            input,
            positions: tokens
                .iter()
                .map(|token| positions.advance(input, token.start))
                .collect(),
            tokens,
            index: 0,
            depth: 0,
        })
    }

    fn pos(&self) -> Pos {
        self.positions[self.index]
    }

    fn current(&self) -> Kind<'a> {
        self.tokens[self.index].kind
    }

    fn at(&self, kind: Kind<'_>) -> bool {
        self.current() == kind
    }

    fn eat(&mut self, kind: Kind<'_>) -> bool {
        if self.at(kind) {
            self.index += 1;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, kind: Kind<'_>, description: &str) -> Result<(), Error> {
        if self.eat(kind) {
            Ok(())
        } else {
            Err(self.expected(description))
        }
    }

    fn expected(&self, description: &str) -> Error {
        let token = &self.tokens[self.index];
        let found = if token.kind == Kind::End {
            "end of input".to_owned()
        } else {
            format!("`{}`", &self.input[token.start..token.end])
        };
        self.pos()
            .error(format!("expected {description}, found {found}"))
    }

    fn name(&mut self, description: &str) -> Result<String, Error> {
        if let Kind::Word(word) = self.current()
            && !is_reserved(word)
        {
            let name = word.to_owned();
            self.index += 1;
            return Ok(name);
        }
        Err(self.expected(description))
    }

    fn nested<T>(&mut self, parse: impl FnOnce(&mut Self) -> Result<T, Error>) -> Result<T, Error> {
        const MAX_NESTING: usize = 128;
        if self.depth == MAX_NESTING {
            return Err(self
                .pos()
                .error(format!("source nesting exceeds {MAX_NESTING} levels")));
        }
        self.depth += 1;
        let result = parse(self);
        self.depth -= 1;
        result
    }

    fn parens<T>(
        &mut self,
        mut element: impl FnMut(&mut Self) -> Result<T, Error>,
    ) -> Result<Vec<T>, Error> {
        self.expect(Kind::OpenParen, "`(`")?;
        let mut items = Vec::new();
        if self.eat(Kind::CloseParen) {
            return Ok(items);
        }
        loop {
            items.push(element(self)?);
            if self.eat(Kind::CloseParen) {
                return Ok(items);
            }
            self.expect(Kind::Comma, "`,` or `)`")?;
        }
    }

    fn param(&mut self) -> Result<Param, Error> {
        let name = self.name("a parameter name")?;
        self.expect(Kind::Colon, "`:`")?;
        let sort = self.name("a sort name")?;
        Ok(Param { name, sort })
    }

    fn sorts(&mut self) -> Result<Vec<String>, Error> {
        self.parens(|p| p.name("a sort name"))
    }

    fn names(&mut self, description: &str) -> Result<Vec<String>, Error> {
        let mut names = vec![self.name(description)?];
        while self.eat(Kind::Comma) {
            names.push(self.name(description)?);
        }
        Ok(names)
    }

    fn declaration(&mut self) -> Result<Decl, Error> {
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

    fn at_auto(&self) -> bool {
        matches!(self.current(), Kind::Word("auto" | "search"))
    }

    fn auto(&mut self) -> Result<Proof, Error> {
        let pos = self.pos();
        let start = self.tokens[self.index].start;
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
        let end = self.tokens[self.index].end;
        self.expect(Kind::Word("auto"), "`auto` after the search hints")?;
        Ok(Proof {
            pos,
            kind: ProofKind::Auto { start, end, hints },
        })
    }

    fn expr(&mut self) -> Result<Expr, Error> {
        self.nested(Self::implication)
    }

    fn implication(&mut self) -> Result<Expr, Error> {
        // Quantifiers and implications extend to the right.
        if self.eat(Kind::Word("forall")) {
            let param = self.param()?;
            self.expect(Kind::Dot, "`.` after a quantified parameter")?;
            return Ok(Expr::Forall(param, Box::new(self.expr()?)));
        }

        let left = self.disjunction()?;
        if self.eat(Kind::Word("implies")) {
            Ok(Expr::Imp(Box::new(left), Box::new(self.expr()?)))
        } else {
            Ok(left)
        }
    }

    fn disjunction(&mut self) -> Result<Expr, Error> {
        let left = self.equality()?;
        if self.eat(Kind::Word("or")) {
            let right = self.nested(Self::disjunction)?;
            Ok(Expr::Or(Box::new(left), Box::new(right)))
        } else {
            Ok(left)
        }
    }

    fn equality(&mut self) -> Result<Expr, Error> {
        let left = self.primary()?;
        if self.eat(Kind::Equal) {
            let right = self.primary()?;
            if self.at(Kind::Equal) {
                return Err(self.pos().error("chained equality requires parentheses"));
            }
            Ok(Expr::Eq(Box::new(left), Box::new(right)))
        } else {
            Ok(left)
        }
    }

    fn primary(&mut self) -> Result<Expr, Error> {
        if self.eat(Kind::OpenParen) {
            let expr = self.expr()?;
            self.expect(Kind::CloseParen, "`)` after the expression")?;
            Ok(expr)
        } else if self.eat(Kind::Word("false")) {
            Ok(Expr::False)
        } else {
            self.application("an expression")
        }
    }

    fn application(&mut self, description: &str) -> Result<Expr, Error> {
        let name = self.name(description)?;
        if self.at(Kind::OpenParen) {
            Ok(Expr::App(name, self.parens(Self::expr)?))
        } else {
            Ok(Expr::Name(name))
        }
    }

    fn proof(&mut self) -> Result<Proof, Error> {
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

    fn proof_block(&mut self, pos: Pos, theorem_level: bool) -> Result<Proof, Error> {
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

fn is_reserved(word: &str) -> bool {
    matches!(
        word,
        "_" | "sort"
            | "function"
            | "predicate"
            | "data"
            | "def"
            | "axiom"
            | "theorem"
            | "requires"
            | "show"
            | "proof"
            | "auto"
            | "search"
            | "have"
            | "exact"
            | "refl"
            | "orLeft"
            | "orRight"
            | "congr"
            | "induction"
            | "generalizing"
            | "with"
            | "fun"
            | "false"
            | "forall"
            | "implies"
            | "or"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_declarations_and_preserves_proof_application_groups() {
        let decls = parse(
            r#"// Signature.
sort L
function alpha(L) -> L
predicate P(L)
axiom reflexive(x: L) { P(x) }
theorem example(x: L) requires h: P(x), h2: P(alpha(x)) {
    show P(alpha(x))
    proof {
        have first = fact(alpha(x))(h)(lemma(x))
        exact first
    }
}"#,
        )
        .unwrap();
        assert_eq!(decls.len(), 5);
        assert!(matches!(&decls[0].kind, DeclKind::Sort));
        assert!(
            matches!(&decls[1].kind, DeclKind::Function(from, to) if from == &["L"] && to == "L")
        );
        assert!(
            matches!(&decls[2].kind, DeclKind::Function(from, to) if from == &["L"] && to == "Bool")
        );
        let DeclKind::Theorem {
            requires, proof, ..
        } = &decls[4].kind
        else {
            panic!("expected theorem")
        };
        assert_eq!(
            requires.iter().map(|p| p.0.as_str()).collect::<Vec<_>>(),
            ["h", "h2"]
        );
        let ProofKind::Block(bindings, conclusion) = &proof.kind else {
            panic!("expected proof block")
        };
        assert_eq!(bindings[0].0, "first");
        let ProofKind::Apply(head, groups) = &bindings[0].1.kind else {
            panic!("expected application")
        };
        assert_eq!(head, "fact");
        assert_eq!(groups.len(), 3);
        assert!(
            matches!(&groups[0][0].kind, ProofKind::Apply(name, argument) if name == "alpha" && argument.len() == 1)
        );
        assert!(
            matches!(&conclusion.kind, ProofKind::Apply(name, args) if name == "first" && args.is_empty())
        );
    }

    #[test]
    fn handles_equation_boundaries_and_formula_precedence() {
        let decls = parse(
            r#"data E = Leaf | Node(E, E)
def holds(x: E) -> Bool {
    holds(Leaf) = false
    holds(Node(l,r)) = forall t: E. P(t) or Q(t) implies f(l) = f(r)
}"#,
        )
        .unwrap();
        let DeclKind::Data(constructors) = &decls[0].kind else {
            panic!("expected datatype")
        };
        assert!(constructors[0].fields.is_empty());
        assert_eq!(constructors[1].fields, ["E", "E"]);

        let DeclKind::Def(_, sort, equations) = &decls[1].kind else {
            panic!("expected definition")
        };
        assert_eq!(sort, "Bool");
        assert_eq!(equations.len(), 2);
        assert!(matches!(equations[0].rhs, Expr::False));
        assert_eq!(equations[1].pos, Pos { line: 4, column: 5 });

        let Expr::Forall(param, body) = &equations[1].rhs else {
            panic!("expected quantifier")
        };
        assert_eq!(param.name, "t");
        let Expr::Imp(premise, conclusion) = &**body else {
            panic!("expected implication")
        };
        assert!(matches!(**premise, Expr::Or(..)));
        assert!(matches!(**conclusion, Expr::Eq(..)));
    }

    #[test]
    fn preserves_induction_cases_lambdas_and_congruence_slots() {
        let decls = parse(
            r#"theorem example(e: E) requires h: P(e) {
    show f(e) = g(e)
    proof {
        induction e generalizing h {
            Leaf => refl
            Node(l,r) with ihL, ihR => {
                have left = ihL(fun x hx => h(x)(orLeft(hx)))
                have right = ihR(fun x hx => h(x)(orRight(hx)))
                exact congr op(e, _, _)(left, right)
            }
        }
    }
}"#,
        )
        .unwrap();
        let DeclKind::Theorem { proof, .. } = &decls[0].kind else {
            panic!("expected theorem")
        };
        let ProofKind::Induction {
            var,
            generalizing,
            cases,
        } = &proof.kind
        else {
            panic!("expected induction")
        };
        assert_eq!(var, "e");
        assert_eq!(generalizing, &["h"]);
        assert_eq!(cases[0].constructor, "Leaf");
        assert!(matches!(cases[0].proof.kind, ProofKind::Refl));
        let node = &cases[1];
        assert_eq!(
            node.pos,
            Pos {
                line: 6,
                column: 13
            }
        );
        assert_eq!(node.fields, ["l", "r"]);
        assert_eq!(node.hypotheses, ["ihL", "ihR"]);
        let ProofKind::Block(bindings, conclusion) = &node.proof.kind else {
            panic!("expected case block")
        };
        let ProofKind::Apply(_, groups) = &bindings[0].1.kind else {
            panic!("expected hypothesis application")
        };
        assert!(
            matches!(&groups[0][0].kind, ProofKind::Fun(binders, _) if binders == &["x", "hx"])
        );
        let ProofKind::Congr(head, slots, arguments) = &conclusion.kind else {
            panic!("expected congruence")
        };
        assert_eq!(head, "op");
        assert!(matches!(slots.as_slice(), [Some(Expr::Name(name)), None, None] if name == "e"));
        assert_eq!(arguments.len(), 2);
    }

    #[test]
    fn leaves_missing_case_hypotheses_to_the_kernel() {
        let decls = parse(
            "theorem t(e: E) { show f(e) = f(e) proof { induction e { Node(l,r) => refl } } }",
        )
        .unwrap();
        let DeclKind::Theorem { proof, .. } = &decls[0].kind else {
            panic!("expected theorem")
        };
        let ProofKind::Induction { cases, .. } = &proof.kind else {
            panic!("expected induction")
        };
        assert!(cases[0].hypotheses.is_empty());
    }

    #[test]
    fn reports_missing_delimiters_proofs_and_unexpected_input() {
        for (input, line, column, message) in [
            ("sort A\nfunction f(A -> A", 2, 14, "expected `,` or `)`"),
            ("axiom a(x: A) { P(x)\n", 2, 1, "expected `}`"),
            ("sort Θ // 🙂\r\nfunction f(Θ) => Θ", 2, 15, "expected `->`"),
            ("sort Θ ?", 1, 8, "unexpected character"),
            (
                "theorem t() { show P(x) proof {} }",
                1,
                32,
                "expected `exact`",
            ),
            ("axiom p() { x = y = z }", 1, 19, "chained equality"),
            ("sort sort", 1, 6, "expected a declaration name"),
            ("sort A stray", 1, 8, "expected a declaration"),
        ] {
            let error = parse(input).unwrap_err();
            assert_eq!(error.pos, Pos { line, column }, "{input:?}");
            assert!(
                error.message.contains(message),
                "{input:?}: {}",
                error.message
            );
        }
    }

    #[test]
    fn reports_excessive_nesting() {
        let opens = "(".repeat(256);
        let closes = ")".repeat(256);
        let source = format!("axiom p() {{ {opens}P(x){closes} }}");
        assert!(
            parse(&source)
                .unwrap_err()
                .message
                .contains("source nesting")
        );
        let disjunctions = "P(x) or ".repeat(256);
        let source = format!("axiom p() {{ {disjunctions}P(x) }}");
        assert!(
            parse(&source)
                .unwrap_err()
                .message
                .contains("source nesting")
        );
    }
}
