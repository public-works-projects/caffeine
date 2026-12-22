//! The header controls of the views of the solver's cases, as choices their
//! area lays out: in the header when there is room, in its menu when not.

use std::rc::Rc;

use gpui_kit::{Context, SharedString, Window};

use crate::{
    cases::{Choice, label},
    editor::Control,
    suggestion::Case,
};

/// A menu of the reply's cases. `pick` is told the case chosen.
pub fn picker<E: 'static>(
    cases: &[Case],
    shown: Option<&Case>,
    pick: fn(&mut E, Choice, &mut Window, &mut Context<E>),
    cx: &mut Context<E>,
) -> Control {
    let view = cx.weak_entity();
    let shown = shown.map(label);
    let choices: Vec<Choice> = cases.iter().map(Choice::of).collect();
    let options = cases.iter().map(|case| {
        let state = if case.checked { "  (checked)" } else { "" };
        SharedString::from(format!("{}{state}", label(case)))
    });
    Control {
        name: "Case",
        current: cases.iter().position(|case| Some(label(case)) == shown),
        options: options.collect(),
        menu: true,
        pick: Rc::new(move |index, window, cx| {
            let Some(choice) = choices.get(index).cloned() else {
                return;
            };
            let _ = view.update(cx, |view, cx| pick(view, choice, window, cx));
        }),
    }
}

/// One button per option, the current one marked. `pick` is told the index
/// of the option chosen.
pub fn switch<E: 'static>(
    name: &'static str,
    options: &[&str],
    current: usize,
    pick: fn(&mut E, usize, &mut Window, &mut Context<E>),
    cx: &mut Context<E>,
) -> Control {
    let view = cx.weak_entity();
    Control {
        name,
        current: Some(current),
        options: options
            .iter()
            .map(|option| SharedString::new(*option))
            .collect(),
        menu: false,
        pick: Rc::new(move |index, window, cx| {
            let _ = view.update(cx, |view, cx| pick(view, index, window, cx));
        }),
    }
}
