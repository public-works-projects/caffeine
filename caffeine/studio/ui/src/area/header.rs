//! The area header: editor type, title, and the area menu. The title is
//! also the handle an area is dragged by.

use std::rc::Rc;

use gpui_kit::{
    base::dock::{DragPanel, PanelId},
    component::{
        ActiveTheme, Sizable,
        button::{Button, ButtonVariants},
        menu::{DropdownMenu, PopupMenu, PopupMenuItem},
    },
    prelude::*,
    *,
};

use super::{Area, HEADER_HEIGHT, controls};
use crate::commands::{
    CloseArea, LoadExample, ResetLayout, SplitDown, SplitRight, SwapWithNext, ToggleMaximise,
};
use crate::document::Document;
use crate::editor::{Control, EditorTypes};
use crate::examples::{self, Topic};
use crate::icons::{self, Kind};

/// Where the built site keeps the credits of the bundled icons.
const CREDITS: &str = "./icon-credits.txt";

/// How much of the window's height the area menu may take.
const MENU_SHARE: f32 = 0.85;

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

/// The least width left to the title before the controls give way.
const TITLE: f32 = 40.;

/// The editor types as menu items, the one shown marked.
fn type_items(
    menu: PopupMenu,
    types: &EditorTypes,
    shown: &'static str,
    area: &WeakEntity<Area>,
) -> PopupMenu {
    types.iter().fold(menu, |menu, editor| {
        let (area, kind) = (area.clone(), editor.kind);
        let mark = if kind == shown { "  (shown)" } else { "" };
        let item = PopupMenuItem::new(format!("{}{mark}", editor.label));
        menu.item(item.on_click(move |_, window, cx| {
            let _ = area.update(cx, |area, cx| area.show(kind, window, cx));
        }))
    })
}

/// The control, made to hand the keyboard back to the editor once it is
/// used: after the button or menu that was clicked has settled its own focus.
fn returning(mut control: Control, editor: &FocusHandle) -> Control {
    let (pick, editor) = (control.pick, editor.clone());
    control.pick = Rc::new(move |index, window, cx| {
        pick(index, window, cx);
        let editor = editor.clone();
        window.defer(cx, move |window, cx| editor.focus(window, cx));
    });
    control
}

/// An example's menu entry: the icon of a text, then what loading it says.
fn example_label(name: &str, window: &Window) -> Div {
    (div().flex().items_center().gap_x_2())
        .child(icons::icon("kind", Kind::Example, window).mt_0())
        .child(format!("Load example: {name}"))
}

/// The examples of one topic. The first of all has a command and a key of
/// its own; the inspection example is listed with the sorts it is about.
fn example_items(menu: PopupMenu, topic: Topic, document: &Entity<Document>) -> PopupMenu {
    let listed = examples::ALL.iter().enumerate();
    let listed = listed.filter(|(_, example)| example.0 == topic);
    let menu = listed.fold(menu, |menu, (index, (_, name, _, _))| {
        if index == examples::FIRST {
            return menu.menu_element(Box::new(LoadExample), |window, _| {
                example_label(examples::ALL[examples::FIRST].1, window)
            });
        }
        let document = document.clone();
        let item = PopupMenuItem::element(move |window, _| example_label(name, window));
        menu.item(item.on_click(move |_, _, cx| examples::load(&document, index, cx)))
    });
    if topic != Topic::Data {
        return menu;
    }
    // Not a text: the solver's views show it and the text stays as it is.
    let document = document.clone();
    let inspect = PopupMenuItem::new("Specialization (inspection, read-only)");
    menu.item(inspect.on_click(move |_, _, cx| {
        document.update(cx, |document, cx| document.inspect_specialization(cx))
    }))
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
        subject: Option<SharedString>,
        color: Hsla,
        cx: &mut Context<Self>,
    ) -> impl IntoElement + use<> {
        let label = format!("{} {title}", self.env.types.get(self.kind()).label);
        let foreground = cx.theme().foreground;
        div()
            .id("handle")
            .flex_1()
            .min_w_0()
            .h_full()
            .flex()
            .items_center()
            .truncate()
            .gap_2()
            .text_color(color)
            .child(title)
            .children(subject.map(|subject| div().text_color(foreground).child(subject)))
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
            .dropdown_menu(move |menu, _, _| type_items(menu, &types, shown, &area))
    }

    /// What the header has room for at the area's width: everything; or
    /// without the editor's controls; or the area's menu alone.
    fn room(&self, controls: &[Control]) -> (bool, bool) {
        let width = self.bounds.get().size.width.as_f32();
        let label = self.env.types.get(self.kind()).label;
        let fixed = controls::button_width(label) + controls::button_width("Area") + 12.;
        let wanted: f32 = controls
            .iter()
            .map(|control| controls::width(control) + 4.)
            .sum();
        (width >= fixed + wanted + TITLE, width >= fixed)
    }

    /// The area's menu. It also holds whatever the header has no room for:
    /// the editor's `controls`, and the editor types when `types` is set.
    fn area_menu(
        &self,
        controls: Vec<Control>,
        types: bool,
        cx: &mut Context<Self>,
    ) -> impl IntoElement + use<> {
        let target = self.editor.focus_handle(cx);
        let (area, kinds, shown) = (cx.weak_entity(), self.env.types.clone(), self.kind());
        let document = self.env.ctx.document.clone();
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
            .dropdown_menu(move |menu, window, cx| {
                // Tall enough for every entry in a window of ordinary height;
                // in a shorter one the menu scrolls.
                let menu = menu.max_h(window.viewport_size().height * MENU_SHARE);
                let menu = match types {
                    true => type_items(menu.label("Editor type"), &kinds, shown, &area).separator(),
                    false => menu,
                };
                let menu = (controls
                    .iter()
                    .fold(menu.scrollable(true), controls::section))
                .action_context(target.clone())
                .menu("Split right", Box::new(SplitRight))
                .menu("Split down", Box::new(SplitDown))
                .menu("Swap with next area", Box::new(SwapWithNext))
                .menu(zoom, Box::new(ToggleMaximise))
                .separator()
                .menu("Close area", Box::new(CloseArea))
                .separator()
                .menu("Reset layout", Box::new(ResetLayout))
                .separator()
                .label("Examples");
                // Each topic's examples are a menu of their own, so that
                // this one fits a window of ordinary height without scrolling.
                let share = window.viewport_size().height * MENU_SHARE;
                let menu = Topic::ALL.iter().fold(menu, |menu, &(topic, name)| {
                    let (target, document) = (target.clone(), document.clone());
                    menu.submenu(name, window, cx, move |menu, _, _| {
                        let menu =
                            (menu.max_h(share).scrollable(true)).action_context(target.clone());
                        example_items(menu, topic, &document)
                    })
                });
                // The icons' authors and licences, as the site serves them.
                menu.separator().link("Icon credits", CREDITS)
            })
    }

    pub(super) fn header(
        &self,
        active: bool,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> impl IntoElement + use<> {
        let focus = self.editor.focus_handle(cx);
        let controls = self.editor.controls(window, cx).into_iter();
        let controls: Vec<Control> = controls.map(|control| returning(control, &focus)).collect();
        let (inline, types) = self.room(&controls);
        let drawn: Vec<AnyElement> = match inline {
            true => controls.iter().map(controls::inline).collect(),
            false => Vec::new(),
        };
        let collapsed = if inline { Vec::new() } else { controls };
        let title = self.editor.title(cx);
        let subject = self.editor.subject(cx);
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
            .when(types, |header| header.child(self.type_menu(cx)))
            .child(self.handle(title, subject, text, cx))
            .children(drawn)
            .child(self.area_menu(collapsed, !types, cx))
    }
}
