//! FW-RANK. [SMTLIBBitVectors27], :values. A literal specifies the
//! unsigned bit pattern. Sign belongs to a comparison or overflow test.
use super::{Error, Expr, Kind, ParsedExpr, Parser, application};
use caffeine_kernel::syntax::word;

impl Parser<'_> {
    pub(super) fn word_call(&mut self, source: &str, indent: usize) -> Result<ParsedExpr, Error> {
        let token = self.bump();
        self.document.contextual.insert(token.start);
        self.require_continuation(indent)?;
        if source == "word" {
            return self.parenthesized(|p| {
                let width = p.word_digits(2)?;
                p.expect(Kind::Symbol(","), "a comma before the word payload")?;
                let bits = p.word_digits(20)?;
                let head = format!("$word.{width}.{bits}");
                if word::literal(&head).is_none() {
                    return Err(token.pos.error(
                        "expected a width from 1 to 64 and an unsigned value fitting that width",
                    ));
                }
                Ok(ParsedExpr::leaf(Expr::Name(head)))
            });
        }
        let rank = word::rank(source).ok_or_else(|| token.pos.error("unknown word operation"))?;
        let args = self.arguments(|p| p.parsed_expr(indent))?;
        if args.len() != 2 {
            return Err(token
                .pos
                .error(format!("{source} expects two words of the same width")));
        }
        application(rank.into(), args, token.pos)
    }

    fn word_digits(&mut self, max: usize) -> Result<String, Error> {
        if let Kind::Number(n) = self.current().kind
            && n.len() <= max
        {
            self.bump();
            return Ok(n.into());
        }
        Err(self.expected("an unsigned decimal word parameter"))
    }
}
