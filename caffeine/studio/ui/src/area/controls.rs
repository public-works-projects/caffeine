//! How an area lays out its editor's controls: in the header when they fit,
//! as entries of the area's menu when they do not.

use gpui_kit::{
    component::{
        Selectable, Sizable,
        button::{Button, ButtonVariants},
        menu::{DropdownMenu, PopupMenu, PopupMenuItem},
    },
    prelude::*,
    *,
};

use crate::editor::Control;

/// Rough widths at the header's text size, for deciding what fits.
const GLYPH: f32 = 6.5;
const PADDING: f32 = 14.;

/// About how wide a header button with this label is.
pub fn button_width(label: &str) -> f32 {
    label.chars().count() as f32 * GLYPH + PADDING
}

/// About how wide the control is when it is drawn in the header.
pub fn width(control: &Control) -> f32 {
    match control.menu {
        true => button_width(shown(control)),
        false => control
            .options
            .iter()
            .map(|option| button_width(option))
            .sum(),
    }
}

fn shown(control: &Control) -> &str {
    let current = control
        .current
        .and_then(|current| control.options.get(current));
    current.map_or("None", |option| option.as_ref())
}

/// The control as it stands in the header: a dropdown showing the current
/// option, or a row of buttons with the current one marked.
pub fn inline(control: &Control) -> AnyElement {
    if control.menu {
        let (control, name) = (control.clone(), control.name);
        return Button::new(name)
            .xsmall()
            .ghost()
            .compact()
            .label(SharedString::new(shown(&control)))
            .dropdown_menu(move |menu, _, _| options(menu, &control))
            .into_any_element();
    }
    let buttons = control.options.iter().enumerate().map(|(index, option)| {
        let pick = control.pick.clone();
        Button::new((control.name, index))
            .xsmall()
            .ghost()
            .compact()
            .label(option.clone())
            .selected(control.current == Some(index))
            .on_click(move |_, window, cx| pick(index, window, cx))
    });
    div()
        .flex()
        .flex_none()
        .children(buttons)
        .into_any_element()
}

/// The control's options as menu items, the current one marked.
fn options(menu: PopupMenu, control: &Control) -> PopupMenu {
    let items = control.options.iter().enumerate();
    items.fold(menu, |menu, (index, option)| {
        let pick = control.pick.clone();
        let mark = if control.current == Some(index) {
            "  (shown)"
        } else {
            ""
        };
        let item = PopupMenuItem::new(format!("{option}{mark}"));
        menu.item(item.on_click(move |_, window, cx| pick(index, window, cx)))
    })
}

/// The control as a named section of the area's menu.
pub fn section(menu: PopupMenu, control: &Control) -> PopupMenu {
    options(menu.label(control.name), control).separator()
}
