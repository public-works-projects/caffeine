//! Header controls for the views of the solver's cases.

use gpui_kit::{
    component::{
        Selectable, Sizable,
        button::{Button, ButtonVariants},
        menu::{DropdownMenu, PopupMenuItem},
    },
    prelude::*,
    *,
};

use crate::{
    cases::{Choice, label},
    suggestion::Case,
};

/// The controls an editor adds to its area's header. In a narrow area they
/// give way, so the area's own menu stays within reach.
pub fn row() -> Div {
    div().flex().min_w_0().overflow_hidden().gap_1()
}

/// A menu of the reply's cases. `pick` is told the case chosen.
pub fn picker<E: 'static>(
    cases: &[Case],
    shown: Option<&Case>,
    pick: fn(&mut E, Choice, &mut Window, &mut Context<E>),
    cx: &mut Context<E>,
) -> AnyElement {
    let view = cx.weak_entity();
    let shown = shown.map(label);
    let items: Vec<(String, Choice)> = (cases.iter())
        .map(|case| {
            let state = if case.checked { "  (checked)" } else { "" };
            let mark = if shown == Some(label(case)) {
                "  (shown)"
            } else {
                ""
            };
            (format!("{}{state}{mark}", label(case)), Choice::of(case))
        })
        .collect();
    Button::new("case")
        .xsmall()
        .ghost()
        .compact()
        .label(shown.unwrap_or_else(|| "No case".to_owned()))
        .dropdown_menu(move |menu, _, _| {
            items.iter().fold(menu, |menu, (text, choice)| {
                let (view, choice) = (view.clone(), choice.clone());
                menu.item(
                    PopupMenuItem::new(text.clone()).on_click(move |_, window, cx| {
                        let _ = view.update(cx, |view, cx| pick(view, choice.clone(), window, cx));
                    }),
                )
            })
        })
        .into_any_element()
}

/// One small button per option, the current one marked. `pick` is told the
/// index of the option clicked.
pub fn switch<E: 'static>(
    id: &'static str,
    options: &[&str],
    current: usize,
    pick: fn(&mut E, usize, &mut Window, &mut Context<E>),
    cx: &mut Context<E>,
) -> AnyElement {
    let buttons = options.iter().enumerate().map(|(index, option)| {
        Button::new((id, index))
            .xsmall()
            .ghost()
            .compact()
            .label(SharedString::new(*option))
            .selected(index == current)
            .on_click(cx.listener(move |view, _, window, cx| pick(view, index, window, cx)))
    });
    div()
        .flex()
        .flex_none()
        .children(buttons)
        .into_any_element()
}
