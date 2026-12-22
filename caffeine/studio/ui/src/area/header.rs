//! The area header: editor type, title, and the area menu. The title is
//! also the handle an area is dragged by.

use gpui_kit::{
    base::dock::{DragPanel, PanelId},
    component::{
        ActiveTheme, Sizable,
        button::{Button, ButtonVariants},
        menu::{DropdownMenu, PopupMenuItem},
    },
    prelude::*,
    *,
};

use super::{Area, HEADER_HEIGHT};
use crate::commands::{
    CloseArea, ResetLayout, SplitDown, SplitRight, SwapWithNext, ToggleMaximise,
};

/// What follows the pointer while an area is dragged.
struct Ghost(SharedString);

impl Render for Ghost {
    fn render(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let theme = cx.theme();
        div()
            .px_2()
            .h(HEADER_HEIGHT)
            .flex()
            .items_center()
            .text_xs()
            .bg(theme.primary)
            .text_color(theme.primary_foreground)
            .child(self.0.clone())
    }
}

impl Area {
    /// The engine's drag payload for this area, unless it is maximised.
    ///
    /// Built from ids alone: the group's own `context` reads its panels, and
    /// this area is being rendered, so it cannot be read here.
    fn drag(&self, cx: &Context<Self>) -> Option<DragPanel> {
        let group = self.group.upgrade().filter(|_| !self.maximised)?;
        Some(DragPanel::new(
            PanelId::from(cx.entity_id()),
            group.read(cx).node(),
        ))
    }

    /// The title, which an area is dragged by onto another area.
    fn handle(
        &self,
        title: SharedString,
        color: Hsla,
        cx: &mut Context<Self>,
    ) -> impl IntoElement + use<> {
        let label = format!("{} {title}", self.env.types.get(self.kind()).label);
        div()
            .id("handle")
            .flex_1()
            .min_w_0()
            .h_full()
            .flex()
            .items_center()
            .truncate()
            .text_color(color)
            .child(title)
            .when_some(self.drag(cx), |handle, drag| {
                handle.cursor_grab().on_drag(drag, move |_, _, _, cx| {
                    cx.new(|_| Ghost(label.clone().into()))
                })
            })
    }

    fn type_menu(&self, cx: &mut Context<Self>) -> impl IntoElement + use<> {
        let (area, types, shown) = (cx.weak_entity(), self.env.types.clone(), self.kind());
        Button::new("editor-type")
            .xsmall()
            .ghost()
            .compact()
            .label(types.get(shown).label)
            .dropdown_menu(move |menu, _, _| {
                types.iter().fold(menu, |menu, editor| {
                    let (area, kind) = (area.clone(), editor.kind);
                    let mark = if kind == shown { "  (shown)" } else { "" };
                    let item = PopupMenuItem::new(format!("{}{mark}", editor.label));
                    menu.item(item.on_click(move |_, window, cx| {
                        let _ = area.update(cx, |area, cx| area.show(kind, window, cx));
                    }))
                })
            })
    }

    fn area_menu(&self, cx: &mut Context<Self>) -> impl IntoElement + use<> {
        let target = self.editor.focus_handle(cx);
        let zoom = if self.maximised {
            "Restore"
        } else {
            "Maximise"
        };
        Button::new("area-menu")
            .xsmall()
            .ghost()
            .compact()
            .label("Area")
            .dropdown_menu(move |menu, _, _| {
                menu.action_context(target.clone())
                    .menu("Split right", Box::new(SplitRight))
                    .menu("Split down", Box::new(SplitDown))
                    .menu("Swap with next area", Box::new(SwapWithNext))
                    .menu(zoom, Box::new(ToggleMaximise))
                    .separator()
                    .menu("Close area", Box::new(CloseArea))
                    .separator()
                    .menu("Reset layout", Box::new(ResetLayout))
            })
    }

    pub(super) fn header(
        &self,
        active: bool,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> impl IntoElement + use<> {
        let extra = self.editor.header(window, cx);
        let title = self.editor.title(cx);
        let theme = cx.theme();
        let (marker, text) = match active {
            true => (theme.primary, theme.foreground),
            false => (theme.transparent, theme.muted_foreground),
        };
        div()
            .flex()
            .flex_none()
            .items_center()
            .gap_1()
            .h(HEADER_HEIGHT)
            .pr_1()
            .text_xs()
            .bg(if active {
                theme.secondary
            } else {
                theme.title_bar
            })
            .border_b_1()
            .border_color(theme.border)
            .child(div().w(px(3.)).h_full().flex_none().bg(marker))
            .child(self.type_menu(cx))
            .child(self.handle(title, text, cx))
            .children(extra)
            .child(self.area_menu(cx))
    }
}
