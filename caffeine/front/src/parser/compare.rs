//! TERM-COMPARE. The comparison header does not declare a term function.
use caffeine_kernel::syntax::{BranchTest, Comparison, Error};

use super::{Kind, Parser, Token, guarded::GuardedArms, offers::SharedOffers};

const OUTCOMES: [Comparison; 3] = [Comparison::Less, Comparison::Equal, Comparison::Greater];

impl<'a> Parser<'a> {
    pub(super) fn at_compare_match(&self) -> bool {
        matches!(
            &self.tokens[self.index..],
            [
                Token {
                    kind: Kind::Word("match"),
                    ..
                },
                Token {
                    kind: Kind::Word("compare"),
                    ..
                },
                Token {
                    kind: Kind::Symbol("("),
                    ..
                },
                ..
            ]
        )
    }

    pub(super) fn compare_arms(
        &mut self,
        theorem: &str,
        start: Token<'_>,
        indent: &str,
        inherited: Option<SharedOffers>,
    ) -> Result<GuardedArms, Error> {
        self.require_continuation(start.indent)?;
        let compare = self.bump();
        self.document.contextual.insert(compare.start);
        self.require_continuation(start.indent)?;
        let (left, right) = self.parenthesized(|parser| {
            let left = parser.expr(start.indent)?;
            parser.expect(Kind::Symbol(","), "`,` between comparison operands")?;
            let right = parser.expr(start.indent)?;
            Ok((left, right))
        })?;
        let guard = compare.start..self.last_end();
        self.require_continuation(start.indent)?;
        self.expect(Kind::Symbol("{"), "`{` before comparison arms")?;
        // The kernel derives the comparison assumptions from both operands.
        self.scalars.register_operator("<");
        let mut order = Vec::with_capacity(OUTCOMES.len());
        let mut arms = Vec::with_capacity(OUTCOMES.len());
        let fallback_indent = format!("{indent}    ");
        while !self.at(Kind::Symbol("}")) {
            let (tag, token) = self.comparison_header(&order)?;
            self.document.contextual.insert(token.start);
            arms.push(self.indented_arm(
                theorem,
                tag.name(),
                token,
                token.start..token.end,
                &fallback_indent,
                inherited.clone(),
            )?);
            order.push(tag);
        }
        if let Some(missing) = OUTCOMES.iter().find(|tag| !order.contains(tag)) {
            return Err(self
                .pos()
                .error(format!("missing comparison arm `{}`", missing.name())));
        }
        self.bump();
        Ok(GuardedArms {
            test: BranchTest::Compare {
                left: Box::new(left),
                right: Box::new(right),
                order,
            },
            arms,
            guards: vec![guard],
        })
    }

    fn comparison_header(
        &mut self,
        order: &[Comparison],
    ) -> Result<(Comparison, Token<'a>), Error> {
        let token = self.current();
        let Some(tag) = OUTCOMES
            .into_iter()
            .find(|tag| token.kind == Kind::Word(tag.name()))
        else {
            return Err(self.expected("`Less`, `Equal` or `Greater` as a comparison arm"));
        };
        if order.contains(&tag) {
            return Err(token
                .pos
                .error(format!("repeated comparison arm `{}`", tag.name())));
        }
        self.bump();
        if self.at(Kind::Symbol("(")) {
            return Err(self.pos().error("comparison arms do not take field names"));
        }
        Ok((tag, token))
    }
}
