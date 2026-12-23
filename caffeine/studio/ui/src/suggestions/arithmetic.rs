//! Under a page's lines: what Z3 reported about arithmetic while it
//! answered, each event set out in parts with the assertion of the query
//! each part is tied to. An event the reader cannot take apart is shown as
//! the language's sentence for it.

use gpui_kit::{component::ActiveTheme, prelude::*, *};

use crate::{
    document::Document,
    evidence::{self, By, Evidence, Premise, Row, Working},
    icons::{self, Kind},
    suggestion::Case,
};

/// Said before a tie the reply found by comparing afterwards.
const NORMALIZED: &str = "matches, once both are normalized,";
/// Said before a tie to an equality one of whose sides the row is.
const EQUALITY_SIDE: &str = "matches one side of the equality";
/// Over the rows of a cut whose derivation Z3 reported.
const COMBINED: &str = "Z3 multiplied each by its number and added them:";
/// Over the rows of a cut it reported no derivation for.
const WHOLE: &str = "It follows from these only because nothing is a fraction.";
const NOT_REPORTED: &str = "Z3 did not report how it combined these.";
/// Beside a row Z3 used as a lower bound.
const TURNED: &str = "(a lower bound: both sides negated first)";
/// In place of words the reply does not give.
const UNAVAILABLE: &str = "unavailable";
/// Said on the event the proposed lines were made from.
const PROPOSED: &str = "the proposed lines were made from this";
/// The width kept for a row's number, and for the words before a part.
const LEAD: Pixels = px(44.);

/// The assertion a part is tied to, by the reason the query has it for;
/// choosing it shows it in the query of this page.
fn tie(
    id: (usize, usize, usize),
    (case, at): (&Case, usize),
    assertion: usize,
    document: &Entity<Document>,
    cx: &App,
) -> Stateful<Div> {
    let reason = match case.origins.get(assertion) {
        Some(reason) => reason.clone(),
        None => format!("assertion {}", assertion + 1),
    };
    let document = document.clone();
    (div().id(("tie", id.0 * 4096 + id.1 * 64 + id.2)))
        .text_color(cx.theme().link)
        .cursor_pointer()
        .hover(|tie| tie.underline())
        .on_click(move |_, _, cx| {
            document.update(cx, |document, cx| {
                document.point_assertion(at, assertion, cx)
            });
        })
        .child(reason)
}

/// The proposed lines that add facts up, divide and round, in words: the
/// multipliers and the divisor are the language's, from its own lines, and
/// are not said of Z3. Nothing when the lines are not of that shape.
fn reconstruction(case: &Case, accepted: bool, window: &Window, cx: &App) -> Option<Div> {
    let (sum, round) = evidence::rounding(&case.lines)?;
    let (By::Sum(parts), By::Round { divisor, .. }) = (&sum.by, &round.by) else {
        return None;
    };
    let theme = cx.theme();
    let (dim, mono) = (theme.muted_foreground, theme.mono_font_family.clone());
    let parts: Vec<String> = (parts.iter())
        .map(|(number, fact)| format!("{number} × {fact}"))
        .collect();
    let step = |how: String, line: &Working| {
        (div().flex().flex_wrap().gap_x_2().pl_4())
            .child(div().text_color(dim).child(how))
            .child(div().child("→"))
            .child(
                div()
                    .font_family(mono.clone())
                    .child(line.statement.clone()),
            )
            .child(div().text_color(dim).child(format!("({})", line.name)))
    };
    let title = match accepted {
        true => "Caffeine's reconstruction (checked)",
        false => "Caffeine's reconstruction",
    };
    Some(
        (div().flex().flex_col().ml_4().mt_1().pl_2())
            .border_l_2()
            .border_color(theme.border)
            .child(
                (div().flex().gap_x_2())
                    .child(icons::icon("rebuilt", Kind::ByCaffeine, window))
                    .child(title),
            )
            .child(step(
                format!(
                    "add the supporting facts with these multipliers: {}",
                    parts.join(", ")
                ),
                &sum,
            ))
            .child(step(format!("divide by {divisor} and round"), &round)),
    )
}

/// Every arithmetic event of the page, in order.
pub fn block(
    case: &Case,
    at: usize,
    accepted: bool,
    document: &Entity<Document>,
    window: &Window,
    cx: &App,
) -> Option<Div> {
    let events = (case.typed_events.iter()).filter(|event| event.kind == "arithmetic");
    let proposed = (case.arithmetic_origin.as_ref()).and_then(|origin| origin.event);
    let theme = cx.theme();
    let (dim, mono) = (theme.muted_foreground, theme.mono_font_family.clone());
    // Words the reply does not give are said to be unavailable.
    let fact = |text: Option<&str>| match text {
        Some(text) => (div().min_w_0().max_w_full())
            .font_family(mono.clone())
            .child(text.to_owned()),
        None => div().text_color(dim).child(UNAVAILABLE),
    };
    let lead = |words: &str| {
        div()
            .w(LEAD)
            .flex_none()
            .text_color(dim)
            .child(words.to_owned())
    };
    let blocks = events.filter_map(|event| {
        let sentence = case.observations.get(event.index)?;
        let read = evidence::read(&event.data);
        let heading = (div().flex().flex_wrap().gap_x_2())
            .child(icons::icon("by", Kind::BySolver, window))
            .child(format!("event {}", event.index + 1))
            .child(match &read {
                Some(read) => read.title().to_owned(),
                None => sentence.clone(),
            })
            .children(
                (proposed == Some(event.index))
                    .then(|| div().text_color(theme.success).child(PROPOSED)),
            );
        let Some(read) = read else {
            return Some(div().child(heading));
        };
        let row = |(place, row): (usize, &Row), weight: Option<&Premise>| {
            let id = (at, event.index, place + 1);
            let tied = row.assertion.map(|assertion| {
                // How the reply matched the row to the assertion: an aid
                // to the reader, not what Z3 used.
                let note = match row.binding.as_deref() {
                    Some("normalized") => Some(NORMALIZED.to_owned()),
                    Some("equality_side") => Some(EQUALITY_SIDE.to_owned()),
                    Some(other) => Some(format!("matches ({other})")),
                    None => None,
                };
                (div().flex().flex_wrap().gap_x_2())
                    .children(note.map(|note| div().text_color(dim).child(note)))
                    .child(tie(id, (case, at), assertion, document, cx))
            });
            // A number Z3 reported for the row in its own derivation.
            let number = weight.map(|weight| &weight.coefficient);
            let turned = weight
                .filter(|weight| weight.lower)
                .map(|_| div().text_color(dim).child(TURNED));
            let number = number.or(row.coefficient.as_ref()).map(|number| {
                (div().w(LEAD).flex_none().text_right())
                    .font_family(mono.clone())
                    .child(format!("{number} ×"))
            });
            (div().flex().flex_wrap().gap_x_2().pl_4())
                .child(number.unwrap_or_else(|| lead("")))
                .child(fact(row.text.as_deref()))
                .children(turned)
                .children(tied)
        };
        let body = match &read {
            Evidence::Rewrite {
                before,
                after,
                assertion,
            } => {
                let tied = assertion.map(|assertion| {
                    tie((at, event.index, 0), (case, at), assertion, document, cx)
                });
                (div().flex().flex_col().pl_4())
                    .child(
                        (div().flex().flex_wrap().gap_x_2())
                            .child(lead("before"))
                            .child(fact(before.as_deref()))
                            .children(tied),
                    )
                    .child(
                        (div().flex().flex_wrap().gap_x_2())
                            .child(lead("after"))
                            .child(fact(after.as_deref())),
                    )
            }
            Evidence::Cut {
                rows, derivation, ..
            } => {
                // Z3's own account of the cut when its report has one; a
                // row it gives no number for is shown with none.
                let weight = |place: usize| {
                    let premises = derivation.iter().flat_map(|found| &found.premises);
                    premises.into_iter().find(|premise| premise.row == place)
                };
                let (how, then) = match derivation {
                    Some(found) => (
                        COMBINED,
                        format!(
                            "That gives a bound of {}; because the values are whole numbers, {}.",
                            found.pre_floor, found.floor
                        ),
                    ),
                    None => (WHOLE, NOT_REPORTED.to_owned()),
                };
                let rows = rows.iter().enumerate();
                (div().flex().flex_col())
                    .child(div().pl_4().text_color(dim).child(how))
                    .children(rows.map(|(place, found)| row((place, found), weight(place))))
                    .child(div().pl_4().text_color(dim).child(then))
                    .child(
                        (div().flex().flex_wrap().gap_x_2().pl_4())
                            .child(lead("so"))
                            .child(fact(read.conclusion().flatten())),
                    )
            }
            _ => {
                let conclusion = read.conclusion().map(|conclusion| {
                    (div().flex().flex_wrap().gap_x_2().pl_4())
                        .child(lead("so"))
                        .child(fact(conclusion))
                });
                (div().flex().flex_col())
                    .children((read.reading()).map(|how| div().pl_4().text_color(dim).child(how)))
                    .children(read.rows().iter().enumerate().map(|found| row(found, None)))
                    .children(conclusion)
            }
        };
        // Beside a cut the lines were made from: what the language itself
        // checked, with the numbers the solver's report does not carry.
        let rebuilt = matches!(read, Evidence::Cut { .. }) && proposed == Some(event.index);
        let rebuilt = rebuilt.then(|| reconstruction(case, accepted, window, cx));
        Some(
            (div().flex().flex_col())
                .child(heading)
                .child(body)
                .children(rebuilt.flatten()),
        )
    });
    let blocks: Vec<Div> = blocks.collect();
    (!blocks.is_empty()).then(|| {
        let heading = format!("What Z3 reported about the arithmetic ({})", blocks.len());
        (div().flex().flex_col().gap_y_1().pt_1())
            .child(div().text_color(dim).child(heading))
            .children(blocks)
    })
}
