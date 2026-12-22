//! A reported numeric decrease is a separate goal at the blocked application.
use super::{
    CloseCase, Document, Edit, EditTarget, Inspection, Progress, Value, json, query, source,
};
use crate::parser;
use crate::session::arithmetic;
use caffeine_kernel::syntax::Pos;
use std::{collections::BTreeSet, ops::Range};

const EDIT_LIMIT: usize = 32;

impl Inspection<'_> {
    pub(super) fn decrease(
        &mut self,
        doc: &mut Document,
        case: &CloseCase,
        pos: Pos,
        statement: &str,
        contingent: bool,
    ) -> (Value, Result<(Progress, Vec<CloseCase>), String>) {
        let span = use_span(&self.working, doc, pos);
        let authored = span.as_ref().and_then(|span| {
            authored_span(
                self.submitted,
                source::original(&self.insertions, span.start)?,
            )
        });
        let pos = authored
            .as_ref()
            .and_then(|span| position(self.submitted_source, span.start));
        let mut page = self.page(doc, case, &query::Query::default(), contingent);
        page["source_range"] = json!(authored);
        page["decrease"] = json!({
            "line": pos.map(|pos| pos.line), "column": pos.map(|pos| pos.column),
            "statement": statement,
        });
        let at = span.filter(|_| authored.is_some()).map(|span| span.start);
        let result = self.suggest_decrease(doc, case, at, statement, &mut page);
        (page, result)
    }

    fn suggest_decrease(
        &mut self,
        doc: &mut Document,
        case: &CloseCase,
        at: Option<usize>,
        statement: &str,
        page: &mut Value,
    ) -> Result<(Progress, Vec<CloseCase>), String> {
        if !self.suggest {
            return Err("This use needs an earlier decrease check.".into());
        }
        if self.decrease_edits >= EDIT_LIMIT {
            return Err("The session reached its limit on proposed decrease checks.".into());
        }
        let at = at.ok_or("Missing authored recursive use")?;
        let (pos, _) = case.decrease.as_ref().ok_or("Missing decrease")?;
        if !super::progress::preserves_target(doc, &case.goal.theorem, *pos) {
            return Err("An inserted decrease would change an earlier @goal reference.".into());
        }
        let close = format!("close {statement}");
        let first = self.try_decrease(doc, case, at, std::slice::from_ref(&close));
        let error = match first {
            Ok(progress) => {
                page["lines"] = json!([close]);
                return Ok(progress);
            }
            Err(error) => error,
        };

        let step = self
            .trace
            .start("decrease_arithmetic", json!({"statement":statement}));
        let mut rows = arithmetic::decrease(&case.goal, &mut BTreeSet::new());
        step.finish(
            if rows.is_empty() { "open" } else { "ok" },
            json!({"lines":rows}),
        );
        if rows.is_empty() {
            return Err(error);
        }
        rows.push(close);
        let progress = self.try_decrease(doc, case, at, &rows)?;
        page["lines"] = json!(rows);
        page["arithmetic_origin"] = json!({"kind":"source"});
        Ok(progress)
    }

    fn try_decrease(
        &mut self,
        doc: &mut Document,
        case: &CloseCase,
        at: usize,
        lines: &[String],
    ) -> Result<(Progress, Vec<CloseCase>), String> {
        let step = self.trace.start("decrease_working", json!({"offset":at}));
        let source = insert(&self.working, at, lines)
            .ok_or("Decrease working is not editable")
            .inspect_err(|e| step.reject(e))?;
        step.finish("ok", json!({"lines":lines}));
        self.advance(
            doc,
            case,
            Edit {
                source,
                steps: lines.len(),
            },
            EditTarget::Decrease(at),
        )
    }
}

pub(super) fn use_span(source: &str, doc: &Document, pos: Pos) -> Option<Range<usize>> {
    let start = parser::token_range(source, pos)?.start;
    authored_span(doc, start)
}

pub(super) fn authored_span(doc: &Document, start: usize) -> Option<Range<usize>> {
    doc.use_site(start)?;
    let span = doc.point_at(start)?.span;
    (span.start == start && !span.is_empty()).then_some(span)
}

pub(super) fn position(source: &str, start: usize) -> Option<Pos> {
    let token = parser::tokenize(source)
        .into_iter()
        .find(|token| token.start == start)?;
    Some(Pos {
        line: token.line + 1,
        column: token.column + 1,
    })
}

fn insert(source: &str, at: usize, lines: &[String]) -> Option<String> {
    if lines.is_empty()
        || lines
            .iter()
            .any(|line| line.is_empty() || line.contains(['\r', '\n']))
    {
        return None;
    }
    let before = source.get(..at)?;
    let prefix = before.rsplit(['\r', '\n']).next().unwrap_or("");
    let indent = &prefix[..prefix.len() - prefix.trim_start().len()];
    let newline = if source.contains("\r\n") {
        "\r\n"
    } else if source.contains('\r') && !source.contains('\n') {
        "\r"
    } else {
        "\n"
    };
    let mut updated = before.to_owned();
    let inline = prefix != indent;
    for (i, line) in lines.iter().enumerate() {
        if inline || i != 0 {
            updated.push_str(newline);
            updated.push_str(indent);
            if inline {
                updated.push_str("    ");
            }
        }
        updated.push_str(line);
    }
    // Preserve the use's original lexical indentation for its continuations.
    updated.push_str(newline);
    updated.push_str(indent);
    updated.push_str(source.get(at..)?);
    Some(updated)
}

pub(super) fn after(prior: &CloseCase, cases: &[CloseCase], moved: Pos) -> Progress {
    let committed = |case: &CloseCase| {
        let Some((before, rest)) = case
            .goal
            .instances
            .split_at_checked(prior.goal.instances.len())
        else {
            return false;
        };
        before == prior.goal.instances && rest.first().is_some_and(|(at, _, _)| *at == moved)
    };
    if let Some((i, case)) = cases
        .iter()
        .enumerate()
        .find(|(_, case)| case.goal.case == prior.goal.case)
    {
        return if committed(case) {
            Progress::SameArm(i)
        } else {
            Progress::Pending
        };
    }
    // Every guarded arm must have committed the shared prefix.
    if prior.goal.case.is_none()
        && !cases.is_empty()
        && cases
            .iter()
            .all(|case| case.goal.case.is_some() && committed(case))
    {
        Progress::Branches
    } else {
        Progress::Pending
    }
}
