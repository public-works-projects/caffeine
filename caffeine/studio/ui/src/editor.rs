//! The editor contract: what every editor type provides, and the registry of
//! types by kind. Nothing here knows how areas are tiled.

use std::rc::Rc;

use gpui_kit::{
    AnyView, App, AppContext as _, Context, Entity, FocusHandle, Focusable, Render, SharedString,
    Window,
};
use serde_json::Value;

use crate::{document::Document, module::Module};

/// What an editor is built from: the shared state it is a view onto. A shared
/// selection (focus goal, cursor, time range) would be added here.
#[derive(Clone)]
pub struct EditorCtx {
    pub document: Entity<Document>,
    pub checker: Option<Rc<Module>>,
    /// A view calls this when what its `save` returns has changed.
    pub changed: Rc<dyn Fn(&mut App)>,
}

/// One choice among named options that an editor offers through its area.
#[derive(Clone)]
pub struct Control {
    /// What is being chosen, as its menu section is headed.
    pub name: &'static str,
    pub options: Vec<SharedString>,
    pub current: Option<usize>,
    /// Drawn as a dropdown showing the current option, not as a row of buttons.
    pub menu: bool,
    /// Called with the index of the option chosen.
    pub pick: Rc<dyn Fn(usize, &mut Window, &mut App)>,
}

/// One editor type. Every type is equal: any of them can fill any area, any
/// number of times.
pub trait Editor: Render + Focusable + Sized + 'static {
    /// The name the type is registered and saved under.
    const KIND: &'static str;
    /// The name shown in the type switcher.
    const LABEL: &'static str;

    /// Build a view onto `ctx`, restoring what `save` returned (`Null` when new).
    fn build(ctx: &EditorCtx, saved: &Value, window: &mut Window, cx: &mut Context<Self>) -> Self;

    fn title(&self, cx: &App) -> SharedString;

    /// The part of the document the view is about, when it is about less
    /// than all of it: said in the header after the title.
    fn subject(&self, _: &App) -> Option<SharedString> {
        None
    }

    /// The view's own choices, which its area offers in its header or,
    /// when that is too narrow, in its menu.
    fn controls(&mut self, _: &mut Window, _: &mut Context<Self>) -> Vec<Control> {
        Vec::new()
    }

    /// The view's own state (never the shared state), for the saved layout.
    fn save(&self, _: &App) -> Value {
        Value::Null
    }
}

/// An editor of any type, as an area holds it.
#[derive(Clone)]
pub struct AnyEditor {
    kind: &'static str,
    view: AnyView,
    focus: Rc<dyn Fn(&App) -> FocusHandle>,
    title: Rc<dyn Fn(&App) -> SharedString>,
    subject: Rc<dyn Fn(&App) -> Option<SharedString>>,
    controls: Rc<dyn Fn(&mut Window, &mut App) -> Vec<Control>>,
    save: Rc<dyn Fn(&App) -> Value>,
}

impl AnyEditor {
    fn of<E: Editor>(editor: Entity<E>) -> Self {
        let (focus, title, subject, controls, save) = (
            editor.clone(),
            editor.clone(),
            editor.clone(),
            editor.clone(),
            editor.clone(),
        );
        Self {
            kind: E::KIND,
            view: editor.into(),
            focus: Rc::new(move |cx| focus.read(cx).focus_handle(cx)),
            title: Rc::new(move |cx| title.read(cx).title(cx)),
            subject: Rc::new(move |cx| subject.read(cx).subject(cx)),
            controls: Rc::new(move |window, cx| {
                controls.update(cx, |editor, cx| editor.controls(window, cx))
            }),
            save: Rc::new(move |cx| save.read(cx).save(cx)),
        }
    }

    pub fn kind(&self) -> &'static str {
        self.kind
    }

    pub fn view(&self) -> AnyView {
        self.view.clone()
    }

    pub fn focus_handle(&self, cx: &App) -> FocusHandle {
        (self.focus)(cx)
    }

    pub fn title(&self, cx: &App) -> SharedString {
        (self.title)(cx)
    }

    pub fn subject(&self, cx: &App) -> Option<SharedString> {
        (self.subject)(cx)
    }

    pub fn controls(&self, window: &mut Window, cx: &mut App) -> Vec<Control> {
        (self.controls)(window, cx)
    }

    pub fn save(&self, cx: &App) -> Value {
        (self.save)(cx)
    }
}

pub struct EditorType {
    pub kind: &'static str,
    pub label: &'static str,
    build: fn(&EditorCtx, &Value, &mut Window, &mut App) -> AnyEditor,
}

impl EditorType {
    pub fn build(
        &self,
        ctx: &EditorCtx,
        saved: &Value,
        window: &mut Window,
        cx: &mut App,
    ) -> AnyEditor {
        (self.build)(ctx, saved, window, cx)
    }
}

/// The registered editor types, in menu order.
#[derive(Default)]
pub struct EditorTypes(Vec<EditorType>);

impl EditorTypes {
    pub fn with<E: Editor>(mut self) -> Self {
        self.0.push(EditorType {
            kind: E::KIND,
            label: E::LABEL,
            build: |ctx, saved, window, cx| {
                AnyEditor::of(cx.new(|cx| E::build(ctx, saved, window, cx)))
            },
        });
        self
    }

    pub fn iter(&self) -> impl Iterator<Item = &EditorType> {
        self.0.iter()
    }

    /// The type registered as `kind`, or the first type for an unknown kind.
    pub fn get(&self, kind: &str) -> &EditorType {
        let found = self.0.iter().find(|editor| editor.kind == kind);
        found.unwrap_or_else(|| self.0.first().expect("an editor type is registered"))
    }

    /// The type after `kind` in menu order, wrapping round.
    pub fn after(&self, kind: &str) -> &EditorType {
        let at = self
            .0
            .iter()
            .position(|editor| editor.kind == kind)
            .unwrap_or(0);
        &self.0[(at + 1) % self.0.len()]
    }
}
