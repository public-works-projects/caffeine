//! Proof-level guarded arms. Guard expressions use the term parser.
use std::ops::Range;

use caffeine_kernel::syntax::{BranchTest, Error, GuardArm, Proof, ProofKind};

use super::{
    Kind, Parser, Slot, Token,
    close::{ProofLines, insertion},
    edits::indent_before,
    matching::MatchHeader,
    offers::{SearchHistory, SharedOffers},
    proofs::ParsedProof,
    spans::ScopeSpans,
};

pub(super) struct GuardedArms {
    pub test: BranchTest,
    pub arms: Vec<(GuardArm, ScopeSpans)>,
    pub guards: Vec<Range<usize>>,
}

impl Parser<'_> {
    pub(super) fn guarded_proof(
        &mut self,
        theorem: &str,
        anchor: Token<'_>,
        fallback_indent: &str,
        prefix: ProofLines,
        matched: Option<MatchHeader<'_>>,
    ) -> Result<ParsedProof, Error> {
        let start = matched
            .as_ref()
            .map_or_else(|| self.bump(), |header| header.start);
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
        let GuardedArms { test, arms, guards } = match matched {
            Some(header) => self.expression_match_arms(theorem, header, indent, inherited)?,
            None if start.kind == Kind::Word("cases") => {
                self.ordered_arms(theorem, start, indent, inherited)?
            }
            None => self.if_arms(theorem, start, indent, inherited)?,
        };
        let (arms, scopes) = arms.into_iter().unzip();
        let split_end = self.last_end();
        let close = self.split_close(first_arm_slot)?;
        Ok(ParsedProof {
            proof: Proof {
                pos: start.pos,
                kind: ProofKind::Guarded {
                    prefix: prefix.lines,
                    test,
                    arms,
                    close: close.is_some(),
                },
            },
            scope: ScopeSpans {
                range: anchor.start..self.current().end,
                search: prefix.search,
                lines: prefix.spans,
                close,
                arms: scopes,
                guards,
                split_end: Some(split_end),
                ..ScopeSpans::default()
            },
        })
    }

    fn if_arms(
        &mut self,
        theorem: &str,
        start: Token<'_>,
        indent: &str,
        inherited: Option<SharedOffers>,
    ) -> Result<GuardedArms, Error> {
        let guard_start = self.current().start;
        let guard = self.expr(start.indent)?;
        let guard_span = guard_start..self.last_end();
        let positive = self.guard_arm(
            theorem,
            "if",
            start,
            start.start..guard_span.end,
            indent,
            inherited.clone(),
        )?;
        let negative = self.negative_arm(theorem, start, indent, inherited)?;
        Ok(GuardedArms {
            test: BranchTest::If(guard),
            arms: vec![positive, negative],
            guards: vec![guard_span],
        })
    }

    fn ordered_arms(
        &mut self,
        theorem: &str,
        start: Token<'_>,
        indent: &str,
        inherited: Option<SharedOffers>,
    ) -> Result<GuardedArms, Error> {
        if let Kind::Word(var) = self.current().kind {
            return Err(start.pos.error(format!(
                "Datatype splits now use `match`. Replace `cases {var}` with `match {var}`."
            )));
        }
        self.require_continuation(start.indent)?;
        self.expect(Kind::Symbol("{"), "`{` before ordered cases")?;
        let default_indent = format!("{indent}    ");
        let mut tests = Vec::new();
        let mut arms = Vec::new();
        let mut guards = Vec::new();
        while !self.at(Kind::Word("_")) {
            if self.at(Kind::Symbol("}")) {
                return Err(if tests.is_empty() {
                    self.pos()
                        .error("ordered `cases` requires at least one guard and a final `_` arm")
                } else {
                    self.pos()
                        .error("ordered `cases` requires a final `_` default arm")
                });
            }
            let header = self.current();
            let test = self.statement_expr(header.indent)?.expr;
            let guard = header.start..self.last_end();
            let name = BranchTest::case_name(tests.len());
            let arm = self.indented_arm(
                theorem,
                &name,
                header,
                guard.clone(),
                &default_indent,
                inherited.clone(),
            )?;
            tests.push(test);
            guards.push(guard);
            arms.push(arm);
        }
        let default = self.bump();
        self.document.contextual.insert(default.start);
        if tests.is_empty() {
            return Err(default
                .pos
                .error("ordered `cases` requires at least one guard before `_`"));
        }
        arms.push(self.indented_arm(
            theorem,
            "_",
            default,
            default.start..default.end,
            &default_indent,
            inherited,
        )?);
        if !self.eat(Kind::Symbol("}")) {
            let message = if self.at(Kind::Word("_")) {
                "repeated `_` default arm in ordered `cases`"
            } else {
                "the `_` default arm must be last in ordered `cases`"
            };
            return Err(self.pos().error(message));
        }
        Ok(GuardedArms {
            test: BranchTest::Cases(tests),
            arms,
            guards,
        })
    }

    pub(super) fn indented_arm(
        &mut self,
        theorem: &str,
        case: &str,
        start: Token<'_>,
        header: Range<usize>,
        fallback: &str,
        inherited: Option<SharedOffers>,
    ) -> Result<(GuardArm, ScopeSpans), Error> {
        let (indent, own_line) = indent_before(self.source, start.start);
        self.guard_arm(
            theorem,
            case,
            start,
            header,
            if own_line { indent } else { fallback },
            inherited,
        )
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
        self.expect(Kind::Symbol("{"), "`{` before the guarded arm")?;
        let ParsedProof { proof, mut scope } = self.close_proof(
            theorem,
            Some(case.to_owned()),
            self.current(),
            format!("{indent}    "),
            inherited,
        )?;
        self.expect(Kind::Symbol("}"), "`}` after guarded arm proof")?;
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
