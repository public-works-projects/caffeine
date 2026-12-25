//! Have the checker judge each proposal as a whole document. Where it
//! refuses a new line, the line's next citation is tried.
use super::ask::Asker;
use super::edit::{Edit, Layout, Placed};
use super::gaps::{Gap, Gaps, Halt, Start, Unwind};
use super::page::{Cite, Kind, Line, Row, deny_above, find as row_at, open_single, walk};
use super::print::Printer;
use super::style::{ORDER, Style};
use super::{WORK, form::Forms};
use caffeine_steps::inspection::{Body, Item};
use serde_json::{Value, json};
use std::cell::Cell;
use std::collections::BTreeSet;

pub(in super::super) struct Found {
    pub start: usize,
    pub end: usize,
    pub text: String,
    pub proposal: String,
    pub lines: Vec<Value>,
    /// The cited rules, by their place in the prefix.
    pub offers: BTreeSet<usize>,
    /// False for the last resort, which only lists instances.
    pub explained: bool,
    pub replay: Option<usize>,
}

/// Citations that may be stepped through in one attempt.
const STEPS: usize = 80;
/// Replays spent on leaving out instances that nothing needs.
const TRIMS: usize = 200;
const REFUSED: &str = "The complete edited document did not pass Steps replay";

pub(in super::super) fn find(asker: &mut Asker) -> Result<Found, String> {
    let work = Cell::new(WORK);
    let mut why = None;
    // Whether the first trouble was with lines, not with finding them.
    let mut lines = false;
    let mut keep = |halt, judged| match halt {
        Halt::Solver(error) => Err(error),
        Halt::Open(error) => {
            if why.is_none() {
                (why, lines) = (Some(error), judged);
            }
            Ok(())
        }
    };
    let mut best: Option<Found> = None;
    for start in Gaps::new(asker, &work).starts() {
        if let Some(found) = started(asker, &work, &start, &mut keep)?
            && best
                .as_ref()
                .is_none_or(|best| found.lines.len() < best.lines.len())
        {
            best = Some(found);
        }
    }
    if best.is_none() && has_block(&asker.scope.body) {
        let mut apart = None;
        let mut keep = |halt, judged| {
            if let (Halt::Open(error), false) = (halt, judged) {
                apart.get_or_insert(error);
            }
            Ok(())
        };
        best = started(asker, &work, &Start::Aside, &mut keep)?;
        if best.is_none() {
            best = started(asker, &work, &Start::Whole, &mut keep)?;
        }
        // It speaks of the goal, not of what a case might be for.
        if !lines {
            why = apart.or(why);
        }
    }
    if let Some(found) = best {
        return Ok(found);
    }
    let mut gaps = Gaps::new(asker, &work);
    gaps.bare = true;
    if let Ok(mut rows) = gaps.document().map(|()| gaps.take())
        && judge(asker, rows.clone(), ORDER[0]).is_ok()
    {
        trim(asker, &mut rows);
        if let Ok(found) = judge(asker, rows, ORDER[0]) {
            let explained = false;
            return Ok(Found { explained, ..found });
        }
    }
    let why = why.filter(|why| why != REFUSED);
    let why = why.or_else(|| own_error(asker.source, asker.scope.body.end));
    let why = why.or_else(|| Gaps::new(asker, &work).open_case());
    Err(why.unwrap_or_else(|| REFUSED.into()))
}

fn started(
    asker: &mut Asker,
    work: &Cell<usize>,
    start: &Start,
    keep: &mut impl FnMut(Halt, bool) -> Result<(), String>,
) -> Result<Option<Found>, String> {
    let assumes = *start != Start::Page || has_assume(&asker.scope.body);
    for unwind in [Unwind::No, Unwind::Each, Unwind::Past] {
        for (first, &style) in ORDER.iter().enumerate() {
            if unwind != Unwind::No && !assumes {
                break;
            }
            let mut gaps = Gaps::new(asker, work);
            (gaps.unwind, gaps.first, gaps.start) = (unwind, first, start.clone());
            let found = gaps.document().map(|()| gaps.take());
            let again = found.as_ref().is_ok_and(|found| gaps.asks_again(found));
            let judged = found.is_ok();
            match found.and_then(|gaps| shortest(asker, gaps, style)) {
                Ok(found) if again && !start.aside() => {
                    let other = with_others(asker, work, first, start);
                    let shorter = other.filter(|other| other.lines.len() < found.lines.len());
                    return Ok(Some(shorter.unwrap_or(found)));
                }
                Ok(found) => return Ok(Some(found)),
                Err(halt) => keep(halt, judged)?,
            }
        }
    }
    Ok(None)
}

/// The same with an `else` for each lone `if` of the page that can have one.
fn with_others(
    asker: &mut Asker,
    work: &Cell<usize>,
    first: usize,
    start: &Start,
) -> Option<Found> {
    let mut gaps = Gaps::new(asker, work);
    (gaps.others, gaps.first, gaps.start) = (true, first, start.clone());
    let found = gaps.document().map(|()| gaps.take());
    found.and_then(|gaps| judge(asker, gaps, ORDER[first])).ok()
}

/// A `match` whose cases all say the same is left out where one of them
/// does without it. With one case it stays if the names of its parts save
/// more than the heading costs.
fn shortest(asker: &Asker, mut gaps: Vec<Gap>, style: Style) -> Result<Found, Halt> {
    let mut found = judge(asker, gaps.clone(), style)?;
    let size = |found: &Found| found.text.split_whitespace().map(str::len).sum::<usize>();
    for gap in 0..gaps.len() {
        let mut at = 0;
        for _ in 0..STEPS {
            let mut fewer = gaps.clone();
            if !open_single(&mut fewer[gap].rows, &mut { at }) {
                break;
            }
            match judge(asker, fewer.clone(), style) {
                Ok(other) if size(&other) <= size(&found) => (found, gaps) = (other, fewer),
                _ => at += 1,
            }
        }
    }
    Ok(found)
}

fn has_block(body: &Body) -> bool {
    let mut items = body.items.iter();
    items.any(|item| matches!(item, Item::Block { .. }))
}

fn has_assume(body: &Body) -> bool {
    body.items.iter().any(|item| match item {
        Item::Assume { .. } => true,
        Item::Block { arms, .. } => arms.iter().any(|arm| has_assume(&arm.body)),
        _ => false,
    })
}

// [BelovEtAl2012] §2, Algorithm 1, with the checker as the test. Adapted:
// at most TRIMS replays, and a longer page is not always accepted where a
// shorter one is, so the result need not be the smallest.
/// Leave out the instances that the closing line does not need.
fn trim(asker: &Asker, gaps: &mut Vec<Gap>) {
    let mut left = TRIMS;
    for gap in 0..gaps.len() {
        let mut at = 0;
        while at < gaps[gap].rows.len() && left > 0 {
            let rule = gaps[gap].rows[at].line().map(|line| line.kind);
            if rule == Some(Kind::Rule) {
                left -= 1;
                let mut fewer = gaps.clone();
                fewer[gap].rows.remove(at);
                if judge(asker, fewer.clone(), ORDER[0]).is_ok() {
                    *gaps = fewer;
                    continue;
                }
            }
            at += 1;
        }
    }
}

// Compare [BlanchetteEtAl2016] §6.1, proof preplay: try a proof before it
// is shown. There each step is tried on its own. Here the checker replays
// the whole document, so context and `allow` are judged too.
fn judge(asker: &Asker, mut gaps: Vec<Gap>, style: Style) -> Result<Found, Halt> {
    let source = asker.source;
    gaps.sort_by_key(|gap| gap.end);
    let layout = Layout {
        source,
        forms: &asker.forms,
        style,
        needs_close: asker.scope.needs_close,
    };
    for _ in 0..STEPS {
        let edit = layout.edit(&gaps);
        if source.len() + edit.text.len() > caffeine_steps::MAX_SOURCE_BYTES {
            let text = "Proposed proof exceeds the Steps source limit";
            return Err(Halt::Open(text.into()));
        }
        let mut proposal = source.to_owned();
        proposal.replace_range(edit.start..edit.end, &edit.text);
        let bytes = json!({"bytes":proposal.len()});
        let step = asker.trace.start("steps_replay", bytes);
        let replay = step.id();
        let judged = caffeine_steps::check_source(&proposal, edit.start);
        let judged: Value =
            serde_json::from_str(&judged).map_err(|error| Halt::Open(error.to_string()))?;
        if finished(&judged, edit.start) {
            step.finish("checked", json!({"spec":asker.scope.target.name}));
            return Ok(accepted(asker, &gaps, edit, proposal, replay, style));
        }
        step.finish("rejected", json!({"status":judged["status"]}));
        if !retry(&mut gaps, &edit, &judged["error"]) {
            let line = blamed(&proposal, &edit, &judged["error"]);
            return Err(Halt::Open(line.unwrap_or_else(|| REFUSED.into())));
        }
    }
    Err(Halt::Open(REFUSED.into()))
}

/// Whether the proof around the edit is closed and checked. What the author
/// has yet to write below it is no fault of these lines.
fn finished(judged: &Value, edit: usize) -> bool {
    let starts = |proof: &&Value| {
        let start = proof["span"]["start"].as_u64();
        start.is_some_and(|start| start as usize <= edit)
    };
    let proofs = judged["proofs"].as_array();
    let here = proofs.and_then(|proofs| proofs.iter().rfind(starts));
    here.is_some_and(|proof| proof["checked"] == true)
}

/// The line of the page that the checker refuses as it stands.
fn own_error(source: &str, end: usize) -> Option<String> {
    let judged: Value = serde_json::from_str(&caffeine_steps::check_source(source, end)).ok()?;
    let edit = Edit {
        start: end,
        end,
        text: String::new(),
        placed: vec![],
    };
    blamed(source, &edit, &judged["error"])
}

/// What the author's own line still lacks with all new lines there.
fn blamed(proposal: &str, edit: &Edit, error: &Value) -> Option<String> {
    let at = error["span"]["start"].as_u64()? as usize;
    let mut lines = edit.placed.iter();
    let new = lines.any(|placed| placed.span.contains(&at));
    let line = proposal[at..].lines().next()?.trim();
    let told = error["message"].as_str()?.trim_end_matches('.');
    let own = !new && !line.is_empty() && !line.starts_with(['}', '{']) && line != "close";
    own.then(|| format!("Your line `{line}` still lacks something. {told}."))
}

/// Change the refused line. False when it has no other form.
fn retry(gaps: &mut [Gap], edit: &Edit, error: &Value) -> bool {
    let Some(at) = error["span"]["start"].as_u64() else {
        return false;
    };
    let at = at as usize;
    let line = edit.placed.iter().find(|placed| placed.span.contains(&at));
    let Some((placed, mut number)) = line.and_then(|p| Some((p, p.line.row?))) else {
        return false;
    };
    let rows = &mut gaps[placed.gap].rows;
    let mut again = number;
    match row_at(rows, &mut number) {
        Some(Row::Line(line)) if line.pick + 1 < line.cites.len() => {
            line.pick += 1;
            true
        }
        Some(Row::Assume { hidden, .. }) => !std::mem::replace(hidden, true),
        Some(Row::Line(line)) => {
            // In a case that denies the ones above, start over.
            line.pick = 0;
            deny_above(rows, &mut again) == Some(true)
        }
        _ => false,
    }
}

fn accepted(
    asker: &Asker,
    gaps: &[Gap],
    edit: Edit,
    proposal: String,
    replay: Option<usize>,
    style: Style,
) -> Found {
    let printer = Printer::new(&asker.forms, style);
    let mut offers = BTreeSet::new();
    let rows: Vec<Vec<&Row>> = gaps.iter().map(|gap| listed(&gap.rows)).collect();
    for line in rows.iter().flatten().filter_map(|row| row.line()) {
        if let Cite::Rule(rule) = &line.cites[line.pick] {
            offers.insert(rule.offer);
        }
    }
    let goal = asker.scope.target.goal().to_string();
    let lines = edit.placed.iter().map(|placed| {
        let row = placed.line.row.map(|number| rows[placed.gap][number]);
        report(&printer, placed, row, &goal)
    });
    Found {
        lines: lines.collect(),
        start: edit.start,
        end: edit.end,
        text: edit.text,
        proposal,
        offers,
        explained: true,
        replay,
    }
}

fn listed(rows: &[Row]) -> Vec<&Row> {
    let mut list = vec![];
    walk(rows, &mut |row| list.push(row));
    list
}

fn report(printer: &Printer, placed: &Placed, row: Option<&Row>, goal: &str) -> Value {
    let framing = |kind: &str, formula: &str| json!({"kind":kind,"formula":formula,"premises":[]});
    let mut reason = Value::Null;
    let mut observed = Value::Null;
    let constructed = match row {
        Some(Row::Line(line)) => {
            let cite = &line.cites[line.pick];
            if let Cite::Rule(rule) = cite {
                observed = rule.observed.clone();
            }
            reason = json!(format!("by {}", printer.cite(cite)));
            constructed(printer.forms, line)
        }
        Some(Row::Assume { form, .. }) => framing("assume", &printer.forms.show_premise(*form)),
        _ if placed.line.text == "close" => framing("close", goal),
        _ => Value::Null,
    };
    json!({"text":placed.line.text,"depth":placed.line.depth,"observed":observed,
        "reason":reason,"constructed":constructed})
}

fn constructed(forms: &Forms, line: &Line) -> Value {
    let kind = match (&line.cites[line.pick], line.kind) {
        (Cite::Rule(rule), _) if rule.observed.is_null() => "ground_rule",
        (Cite::Rule(_), _) => "application",
        (Cite::Clash(_), _) => "clash",
        (_, Kind::Equal) => "substitution",
        (_, Kind::Cover { .. } | Kind::Close) => "cover",
        _ => "local",
    };
    let premises: Vec<_> = line.from.iter().map(|&f| forms.show(f)).collect();
    json!({"kind":kind,"formula":forms.show(line.form),"premises":premises})
}
