//! An area: one tile of the window, holding exactly one editor of any type
//! under a thin header. This is the panel the dock engine tiles.

mod controls;
mod header;

use std::{cell::Cell, rc::Rc};

use gpui_kit::{
    base::dock::{Panel, PanelEvent, PanelInfo, PanelState, TabGroup},
    prelude::*,
    *,
};
use serde_json::{Value, json};

use crate::editor::{AnyEditor, EditorCtx, EditorTypes};

/// Also the least height of an area: one that small is its header alone.
pub const HEADER_HEIGHT: Pixels = px(22.);

/// What every area is given by the workspace.
#[derive(Clone)]
pub struct AreaEnv {
    pub ctx: EditorCtx,
    pub types: Rc<EditorTypes>,
    /// Called when an area changes what the saved layout would hold.
    pub changed: Rc<dyn Fn(&mut App)>,
}

pub struct Area {
    env: AreaEnv,
    editor: AnyEditor,
    /// The editors shown here before, one of each type. A type shown again
    /// is the same view, so a Source view comes back with its undo
    /// history, cursor and scroll position.
    shelved: Vec<AnyEditor>,
    /// Contains the editor's focus, so it tells whether this area is active.
    focus: FocusHandle,
    bounds: Rc<Cell<Bounds<Pixels>>>,
    maximised: bool,
    /// The engine's group this area fills; the header starts drags from it.
    group: WeakEntity<TabGroup>,
    _focus: [Subscription; 2],
}

impl Area {
    /// The name areas are saved under in the dock engine's layout.
    pub const PANEL: &'static str = "area";

    pub fn new(
        env: AreaEnv,
        kind: &str,
        saved: &Value,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Self {
        let editor = env.types.get(kind).build(&env.ctx, saved, window, cx);
        let focus = cx.focus_handle();
        let focus_in = cx.on_focus_in(&focus, window, |_, _, cx| cx.notify());
        let focus_out = cx.on_focus_out(&focus, window, |_, _, _, cx| cx.notify());
        Self {
            env,
            editor,
            shelved: Vec::new(),
            focus,
            bounds: Rc::default(),
            maximised: false,
            group: WeakEntity::new_invalid(),
            _focus: [focus_in, focus_out],
        }
    }

    /// Rebuild an area from what `saved` returned.
    pub fn restore(
        env: AreaEnv,
        saved: &Value,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Self {
        Self::new(
            env,
            saved["kind"].as_str().unwrap_or_default(),
            &saved["editor"],
            window,
            cx,
        )
    }

    pub fn saved(&self, cx: &App) -> Value {
        json!({ "kind": self.editor.kind(), "editor": self.editor.save(cx) })
    }

    pub fn kind(&self) -> &'static str {
        self.editor.kind()
    }

    /// Where the area was last painted, in window coordinates.
    pub fn bounds(&self) -> Bounds<Pixels> {
        self.bounds.get()
    }

    pub fn is_active(&self, window: &Window, cx: &App) -> bool {
        self.focus.contains_focused(window, cx)
    }

    pub fn editor(&self) -> &AnyEditor {
        &self.editor
    }

    pub fn set_editor(&mut self, editor: AnyEditor, cx: &mut Context<Self>) {
        self.editor = editor;
        cx.notify();
    }

    /// Show another editor type here. The area stays where it is.
    pub fn show(&mut self, kind: &'static str, window: &mut Window, cx: &mut Context<Self>) {
        if kind == self.kind() {
            return;
        }
        let shelved = self.shelved.iter().position(|editor| editor.kind() == kind);
        let shown = match shelved {
            Some(at) => self.shelved.swap_remove(at),
            None => (self.env.types.get(kind)).build(&self.env.ctx, &Value::Null, window, cx),
        };
        let left = std::mem::replace(&mut self.editor, shown);
        self.shelved.retain(|editor| editor.kind() != left.kind());
        self.shelved.push(left);
        // Deferred: a menu that asked for this hands focus back as it closes.
        let editor = self.editor.focus_handle(cx);
        window.defer(cx, move |window, cx| editor.focus(window, cx));
        (self.env.changed)(cx);
        cx.notify();
    }
}

impl Panel for Area {
    fn panel_name(&self) -> &'static str {
        Self::PANEL
    }

    fn on_added_to(&mut self, group: WeakEntity<TabGroup>, _: &mut Window, cx: &mut Context<Self>) {
        self.group = group;
        cx.notify();
    }

    fn set_zoomed(&mut self, zoomed: bool, _: &mut Window, cx: &mut Context<Self>) {
        self.maximised = zoomed;
        cx.notify();
    }

    fn dump(&self, cx: &App) -> PanelState {
        let mut state = PanelState::new(Self::PANEL);
        state.info = PanelInfo::panel(self.saved(cx));
        state
    }
}

impl EventEmitter<PanelEvent> for Area {}

impl Focusable for Area {
    fn focus_handle(&self, cx: &App) -> FocusHandle {
        self.editor.focus_handle(cx)
    }
}

impl Render for Area {
    fn render(&mut self, window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let active = self.is_active(window, cx);
        let bounds = self.bounds.clone();
        div()
            .track_focus(&self.focus)
            .relative()
            .size_full()
            .flex()
            .flex_col()
            .child(
                canvas(move |painted, _, _| bounds.set(painted), |_, _, _, _| {})
                    .absolute()
                    .size_full(),
            )
            .child(self.header(active, window, cx))
            .child(
                div()
                    .flex_1()
                    .min_h_0()
                    .overflow_hidden()
                    .child(self.editor.view()),
            )
    }
}
