//! The header controls of a view, as choices its
//! area lays out: in the header when there is room, in its menu when not.

use std::rc::Rc;

use gpui_kit::{Context, SharedString, Window};

use crate::editor::Control;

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
