//! Linear proof bodies and their discovery insertion sites.
use caffeine_kernel::syntax::{Error, Proof, ProofKind, ProofLine, Use};
use std::ops::Range;

use super::{
    Kind, Parser, Slot, Token,
    edits::{indent_before, line_start},
    offers::{SearchEvent, SearchHistory, SharedOffers, SlotOffers},
    proofs::ParsedProof,
    spans::ScopeSpans,
};

#[derive(Default)]
pub(super) struct ProofLines {
    pub lines: Vec<ProofLine>,
    pub spans: Vec<Range<usize>>,
    checks: Vec<Range<usize>>,
    last_start: Option<usize>,
    pub search: SearchHistory,
}

impl Parser<'_> {
    pub(super) fn close_proof(
        &mut self,
        theorem: &str,
        case: Option<String>,
        start: Token<'_>,
        fallback_indent: String,
        inherited: Option<SharedOffers>,
    ) -> Result<ParsedProof, Error> {
        let body = self.close_lines()?;
        self.finish_close_proof(theorem, case, start, fallback_indent, inherited, body)
    }

    pub(super) fn finish_close_proof(
        &mut self,
        theorem: &str,
        case: Option<String>,
        start: Token<'_>,
        fallback_indent: String,
        inherited: Option<SharedOffers>,
        body: ProofLines,
    ) -> Result<ParsedProof, Error> {
        let stop = self.current();
        let complete = self.eat(Kind::Word("close"));
        if !self.at(Kind::Symbol("}")) {
            return Err(self.expected(if complete {
                "`}` after `close`"
            } else {
                "`use`, `allow`, `.`, `arith`, `close`, or `}`"
            }));
        }
        let mut offers = body.search.slots(inherited);
        self.check_slots(
            theorem,
            case.as_deref(),
            &fallback_indent,
            &body,
            &mut offers,
        );
        let (stop_indent, own_line) = indent_before(self.source, stop.start);
        // A deeper line would continue the preceding statement. Even an
        // inline body inherits the indentation of its first token's line.
        let indent = if complete && own_line {
            stop_indent.to_owned()
        } else if let Some(last) = body.last_start {
            indent_before(self.source, last).0.to_owned()
        } else {
            fallback_indent
        };
        self.document.slots.push(Slot {
            theorem: theorem.into(),
            case: case.clone(),
            check: None,
            insert: insertion(self.source, stop.start, own_line),
            indent,
            complete,
            body_start: start.start,
            body_end: if complete { stop.end } else { stop.start },
            allows: offers.at(stop.start),
            implicit_else: None,
        });
        Ok(ParsedProof {
            proof: Proof {
                pos: stop.pos,
                kind: ProofKind::Close {
                    lines: body.lines,
                    complete,
                },
            },
            scope: ScopeSpans {
                range: start.start..self.current().end,
                case,
                search: body.search,
                lines: body.spans,
                close: complete.then_some(stop.start..stop.end),
                ..ScopeSpans::default()
            },
        })
    }

    pub(super) fn check_slots(
        &mut self,
        theorem: &str,
        case: Option<&str>,
        fallback_indent: &str,
        body: &ProofLines,
        offers: &mut SlotOffers<'_>,
    ) {
        for (ordinal, span) in body.checks.iter().enumerate() {
            let (indent, own_line) = indent_before(self.source, span.start);
            self.document.slots.push(Slot {
                theorem: theorem.into(),
                case: case.map(str::to_owned),
                check: Some(ordinal),
                insert: insertion(self.source, span.start, own_line),
                indent: if own_line { indent } else { fallback_indent }.to_owned(),
                complete: true,
                body_start: span.start,
                body_end: span.end,
                allows: offers.at(span.start),
                implicit_else: None,
            });
        }
    }

    pub(super) fn close_lines(&mut self) -> Result<ProofLines, Error> {
        let mut body = ProofLines::default();
        loop {
            let start = self.current();
            let line = match start.kind {
                Kind::Word("allow") | Kind::Symbol(".") => {
                    self.search_line(&mut body.search)?;
                    body.last_start = Some(start.start);
                    continue;
                }
                Kind::Word("arith") => ProofLine::Arithmetic(self.arithmetic_line()?),
                Kind::Word("use") => {
                    let item = self.use_line()?;
                    self.statement_break(start.indent)?;
                    ProofLine::Use(item)
                }
                Kind::Word("close") if self.has_check_statement(start) => {
                    self.bump();
                    let statement = self.statement_expr(start.indent)?.expr;
                    self.statement_break(start.indent)?;
                    body.checks.push(start.start..self.last_end());
                    ProofLine::Check {
                        pos: start.pos,
                        statement,
                    }
                }
                _ => return Ok(body),
            };
            body.last_start = Some(start.start);
            body.lines.push(line);
            body.spans.push(start.start..self.last_end());
        }
    }

    fn has_check_statement(&self, close: Token<'_>) -> bool {
        let next = self.tokens[self.index + 1];
        !matches!(next.kind, Kind::Symbol("}") | Kind::End)
            && (next.pos.line == close.pos.line || next.indent > close.indent)
    }

    fn search_line(&mut self, history: &mut SearchHistory) -> Result<(), Error> {
        let start = self.bump();
        let names = if start.kind == Kind::Word("allow") {
            self.comma_list(start.indent, |p| {
                p.require_continuation(start.indent)?;
                let name = p.name("a spec or definition name")?;
                if p.at_sort_tuple(start.indent) {
                    return Err(p
                        .pos()
                        .error("`allow` takes a bare spec or definition name"));
                }
                Ok(Some(name))
            })?
        } else {
            vec![None]
        };
        self.statement_break(start.indent)?;
        for name in names {
            history.push(SearchEvent {
                pos: start.pos,
                name,
                span: start.start..self.last_end(),
            });
        }
        Ok(())
    }

    fn use_line(&mut self) -> Result<Use, Error> {
        let start = self.bump();
        self.require_continuation(start.indent)?;
        let name = self.applied_name("an instance source", start.indent)?;
        let mut arg_spans = Vec::new();
        let args = if self.continuing(start.indent) && self.at(Kind::Symbol("(")) {
            self.arguments(|p| {
                let first = p.current().start;
                let arg = p.expr(start.indent)?;
                arg_spans.push(first..p.last_end());
                Ok(arg)
            })?
        } else {
            Vec::new()
        };
        let mut witness_spans = Vec::new();
        let witnesses = if self.continuing(start.indent) && self.eat(Kind::Word("with")) {
            self.comma_list(start.indent, |p| {
                p.require_continuation(start.indent)?;
                let token = p.current();
                witness_spans.push(token.start..token.end);
                p.declared_name("a witness name")
            })?
        } else {
            Vec::new()
        };
        self.document
            .source_index
            .add_use(start.start, name.clone(), arg_spans, witness_spans);
        Ok(Use {
            pos: start.pos,
            name,
            args,
            witnesses,
        })
    }
}

pub(super) fn insertion(source: &str, offset: usize, own_line: bool) -> usize {
    if own_line {
        line_start(source, offset)
    } else {
        offset
    }
}
