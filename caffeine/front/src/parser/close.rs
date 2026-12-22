//! Linear proof bodies and their discovery insertion sites.
use caffeine_kernel::syntax::{Error, Proof, ProofKind, ProofLine, Use};
use std::ops::Range;

use super::{
    Kind, Parser, Slot, Token,
    edits::{indent_before, line_start},
    offers::{SearchEvent, SearchHistory, SharedOffers},
    proofs::ParsedProof,
    spans::ScopeSpans,
};

#[derive(Default)]
struct ProofLines {
    lines: Vec<ProofLine>,
    spans: Vec<Range<usize>>,
    checks: Vec<Range<usize>>,
    search: SearchHistory,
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
        let ProofLines {
            lines,
            spans,
            checks,
            search,
        } = self.close_lines()?;
        let stop = self.current();
        let complete = self.eat(Kind::Word("close"));
        if !self.at(Kind::Symbol("}")) {
            return Err(self.expected(if complete {
                "`}` after `close`"
            } else {
                "`use`, `allow`, `.`, `arith`, `close`, or `}`"
            }));
        }
        let mut offers = search.slots(inherited);
        for (ordinal, span) in checks.into_iter().enumerate() {
            let (indent, own_line) = indent_before(self.source, span.start);
            self.document.slots.push(Slot {
                theorem: theorem.into(),
                case: case.clone(),
                check: Some(ordinal),
                insert: insertion(self.source, span.start, own_line),
                indent: if own_line {
                    indent.to_owned()
                } else {
                    fallback_indent.clone()
                },
                complete: true,
                body_start: span.start,
                body_end: span.end,
                allows: offers.at(span.start),
            });
        }
        let (stop_indent, own_line) = indent_before(self.source, stop.start);
        let (first_indent, first_own_line) = indent_before(self.source, start.start);
        let indent = if complete && own_line {
            stop_indent.to_owned()
        } else if start.start != stop.start && first_own_line {
            first_indent.to_owned()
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
        });
        Ok(ParsedProof {
            proof: Proof {
                pos: stop.pos,
                kind: ProofKind::Close { lines, complete },
            },
            scope: ScopeSpans {
                range: start.start..self.current().end,
                case,
                search,
                lines: spans,
                close: complete.then_some(stop.start..stop.end),
                ..ScopeSpans::default()
            },
        })
    }

    fn close_lines(&mut self) -> Result<ProofLines, Error> {
        let mut body = ProofLines::default();
        loop {
            let start = self.current();
            let line = match start.kind {
                Kind::Word("allow") | Kind::Symbol(".") => {
                    body.search.push(self.search_line()?);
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
            body.lines.push(line);
            body.spans.push(start.start..self.last_end());
        }
    }

    fn has_check_statement(&self, close: Token<'_>) -> bool {
        let next = self.tokens[self.index + 1];
        !matches!(next.kind, Kind::Symbol("}") | Kind::End)
            && (next.pos.line == close.pos.line || next.indent > close.indent)
    }

    pub(super) fn search_line(&mut self) -> Result<SearchEvent, Error> {
        let start = self.bump();
        let name = if start.kind == Kind::Word("allow") {
            self.require_continuation(start.indent)?;
            Some(self.name("a spec or definition name")?)
        } else {
            None
        };
        self.statement_break(start.indent)?;
        Ok(SearchEvent {
            pos: start.pos,
            name,
            span: start.start..self.last_end(),
        })
    }

    fn use_line(&mut self) -> Result<Use, Error> {
        let start = self.bump();
        self.require_continuation(start.indent)?;
        let name = self.name("an instance source")?;
        let args = if self.continuing(start.indent) && self.at(Kind::Symbol("(")) {
            self.arguments(|p| p.expr(start.indent))?
        } else {
            Vec::new()
        };
        let witnesses = if self.continuing(start.indent) && self.eat(Kind::Word("with")) {
            self.comma_list(start.indent, |p| {
                p.require_continuation(start.indent)?;
                p.name("a witness name")
            })?
        } else {
            Vec::new()
        };
        Ok(Use {
            pos: start.pos,
            name,
            args,
            witnesses,
        })
    }
}

fn insertion(source: &str, offset: usize, own_line: bool) -> usize {
    if own_line {
        line_start(source, offset)
    } else {
        offset
    }
}
