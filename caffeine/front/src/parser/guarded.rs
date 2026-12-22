//! Proof-level conditional arms. Expressions in the guard use the term parser.
use std::ops::Range;

use caffeine_kernel::syntax::{BranchTest, Error, GuardArm, Proof, ProofKind};

use super::{
    Kind, Parser, Slot, Token,
    close::{ProofLines, insertion},
    edits::indent_before,
    offers::{SearchHistory, SharedOffers},
    proofs::ParsedProof,
    spans::ScopeSpans,
};

impl Parser<'_> {
    pub(super) fn guarded_proof(
        &mut self,
        theorem: &str,
        anchor: Token<'_>,
        fallback_indent: &str,
        prefix: ProofLines,
    ) -> Result<ParsedProof, Error> {
        let start = self.bump();
        let guard_start = self.current().start;
        let guard = self.expr(start.indent)?;
        let guard_span = guard_start..self.last_end();
        let (indent, own_line) = indent_before(self.source, start.start);
        let indent = if own_line { indent } else { fallback_indent };
        let inherited = prefix.search.inherit();
        self.check_slots(
            theorem,
            None,
            indent,
            &prefix,
            &mut prefix.search.slots(None),
        );
        let first_arm_slot = self.document.slots.len();
        let (positive, positive_scope) = self.guard_arm(
            theorem,
            "if",
            start,
            start.start..guard_span.end,
            indent,
            inherited.clone(),
        )?;
        let (negative, negative_scope) = self.negative_arm(theorem, start, indent, inherited)?;
        let split_end = self.last_end();
        let close = self.split_close(first_arm_slot)?;
        Ok(ParsedProof {
            proof: Proof {
                pos: start.pos,
                kind: ProofKind::Guarded {
                    prefix: prefix.lines,
                    test: BranchTest::If(guard),
                    arms: vec![positive, negative],
                    close: close.is_some(),
                },
            },
            scope: ScopeSpans {
                range: anchor.start..self.current().end,
                search: prefix.search,
                lines: prefix.spans,
                close,
                arms: vec![positive_scope, negative_scope],
                guards: vec![guard_span],
                split_end: Some(split_end),
                ..ScopeSpans::default()
            },
        })
    }

    fn negative_arm(
        &mut self,
        theorem: &str,
        start: Token<'_>,
        indent: &str,
        inherited: Option<SharedOffers>,
    ) -> Result<(GuardArm, ScopeSpans), Error> {
        let other = self.current();
        if !self.eat(Kind::Word("else")) {
            return Ok(self.implicit_else(theorem, start, indent, inherited));
        }
        let (other_indent, own_line) = indent_before(self.source, other.start);
        self.guard_arm(
            theorem,
            "else",
            other,
            other.start..other.end,
            if own_line { other_indent } else { indent },
            inherited,
        )
    }

    fn guard_arm(
        &mut self,
        theorem: &str,
        case: &str,
        start: Token<'_>,
        header: Range<usize>,
        indent: &str,
        inherited: Option<SharedOffers>,
    ) -> Result<(GuardArm, ScopeSpans), Error> {
        self.require_continuation(start.indent)?;
        self.expect(Kind::Symbol("{"), "`{` before the conditional arm")?;
        let ParsedProof { proof, mut scope } = self.close_proof(
            theorem,
            Some(case.to_owned()),
            self.current(),
            format!("{indent}    "),
            inherited,
        )?;
        self.expect(Kind::Symbol("}"), "`}` after conditional arm proof")?;
        scope.range.start = start.start;
        scope.header = Some(header);
        Ok((
            GuardArm {
                pos: start.pos,
                proof,
            },
            scope,
        ))
    }

    fn implicit_else(
        &mut self,
        theorem: &str,
        start: Token<'_>,
        indent: &str,
        inherited: Option<SharedOffers>,
    ) -> (GuardArm, ScopeSpans) {
        let offset = self.current().start;
        let (_, own_line) = indent_before(self.source, offset);
        let case = Some("else".to_owned());
        self.document.slots.push(Slot {
            theorem: theorem.to_owned(),
            case: case.clone(),
            check: None,
            insert: insertion(self.source, offset, own_line),
            indent: format!("{indent}    "),
            complete: false,
            body_start: offset,
            body_end: offset,
            allows: SearchHistory::default().slots(inherited).at(offset),
            implicit_else: Some(indent.to_owned()),
        });
        (
            GuardArm {
                pos: start.pos,
                proof: Proof {
                    pos: start.pos,
                    kind: ProofKind::Close {
                        lines: Vec::new(),
                        complete: false,
                    },
                },
            },
            ScopeSpans {
                range: offset..offset,
                case,
                ..ScopeSpans::default()
            },
        )
    }
}
