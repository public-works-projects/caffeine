//! Under a page's lines: what Z3 reported about arithmetic while it
//! answered, each event set out in parts with the assertion of the query
//! each part is tied to. An event the reader cannot take apart is shown as
//! the language's sentence for it.

use gpui_kit::{component::ActiveTheme, prelude::*, *};

use crate::{
    document::Document,
    evidence::{self, Evidence, Row},
    icons::{self, Kind},
    suggestion::Case,
};

/// Said of a tie the reply found by comparing afterwards.
const NORMALIZED: &str = "matched after normalizing: for inspection only";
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

/// Every arithmetic event of the page, in order.
pub fn block(
    case: &Case,
    at: usize,
    document: &Entity<Document>,
    window: &Window,
    cx: &App,
) -> Option<Div> {
    let events = (case.typed_events.iter()).filter(|event| event.kind == "arithmetic");
    let proposed = (case.arithmetic_origin.as_ref()).and_then(|origin| origin.event);
    let theme = cx.theme();
    let (dim, mono) = (theme.muted_foreground, theme.mono_font_family.clone());
    let fact = |text: &str| div().font_family(mono.clone()).child(text.to_owned());
    let lead = |words: &str| {
        div()
            .w(LEAD)
            .flex_none()
            .text_color(dim)
            .child(words.to_owned())
    };
    let blocks = events.filter_map(|event| {
        let sentence = case.observations.get(event.index)?;
        let read = evidence::read(sentence, &event.data);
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
        let row = |(place, row): (usize, &Row)| {
            let id = (at, event.index, place + 1);
            let tied = row.assertion.map(|assertion| {
                let note = match row.binding.as_deref() {
                    Some("normalized") => Some(NORMALIZED.to_owned()),
                    Some(other) => Some(other.to_owned()),
                    None => None,
                };
                (div().flex().flex_wrap().gap_x_2())
                    .child(tie(id, (case, at), assertion, document, cx))
                    .children(note.map(|note| div().text_color(dim).child(note)))
            });
            let number = row.coefficient.as_ref().map(|number| {
                (div().w(LEAD).flex_none().text_right())
                    .font_family(mono.clone())
                    .child(format!("{number} ×"))
            });
            (div().flex().flex_wrap().gap_x_2().pl_4())
                .child(number.unwrap_or_else(|| lead("")))
                .child(fact(&row.text))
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
                            .child(fact(before))
                            .children(tied),
                    )
                    .child(
                        (div().flex().flex_wrap().gap_x_2())
                            .child(lead("after"))
                            .child(fact(after)),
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
                    .children(read.rows().iter().enumerate().map(row))
                    .children(conclusion)
            }
        };
        Some(div().flex().flex_col().child(heading).child(body))
    });
    let blocks: Vec<Div> = blocks.collect();
    (!blocks.is_empty()).then(|| {
        let heading = format!("What Z3 reported about the arithmetic ({})", blocks.len());
        (div().flex().flex_col().gap_y_1().pt_1())
            .child(div().text_color(dim).child(heading))
            .children(blocks)
    })
}
