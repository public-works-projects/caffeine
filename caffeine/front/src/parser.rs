mod declarations;
mod formula;
mod proof;
#[cfg(test)]
mod tests;

use caffeine_kernel::syntax::{Decl, Error, Param, Pos, Proof};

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
