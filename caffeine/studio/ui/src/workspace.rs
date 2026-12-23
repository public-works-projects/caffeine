//! The studio window: a thin strip over a tiling of areas. The tiling,
//! resizing, maximising and the saved shape come from the kit's dock engine;
//! the rule (one editor per area, no tabs) and the look are the studio's.

use std::{rc::Rc, sync::Arc, time::Duration};

use gpui_kit::{
    base::dock::{DockArea, DockEvent, DockLayout, DockPlacement, PanelInfo, register_panel},
    component::{
        ActiveTheme, Selectable, Sizable,
        button::{Button, ButtonVariants},
    },
    prelude::*,
    *,
};
use serde_json::Value;
use web_sys::console;

use crate::{
    answer::AnswerEditor,
    area::{Area, AreaEnv, HEADER_HEIGHT},
    document::{Checker, Document},
    editor::{Editor as _, EditorCtx, EditorTypes},
    facts::FactsEditor,
    module::{CHECKER, Module},
    preprocessing::PreprocessingEditor,
    query::QueryEditor,
    run::RunEditor,
    skin::Skin,
    source::SourceEditor,
    storage,
    suggestions::SuggestionsEditor,
    termination::TerminationEditor,
};

/// A change of layout or text is written to storage once it has been quiet this long.
const SAVE_DELAY: Duration = Duration::from_millis(300);

const OLD_FORMS: &str = "This text was saved before the language changed and may use old forms. \
     Load example: twice (Alt+Shift+E) shows the new ones.";

/// The least an area can be dragged to: narrow, and its header alone in height.
const MIN_AREA: Size<Pixels> = size(px(48.), HEADER_HEIGHT);

pub struct Workspace {
    pub(crate) dock: Entity<DockArea>,
    pub(crate) env: AreaEnv,
    _layout: Subscription,
    _save: Option<Task<()>>,
    /// The text as storage has it, or as the studio opened on it.
    kept: SharedString,
    kept_name: SharedString,
    /// Said in the strip until the text is next kept.
    notice: Option<&'static str>,
    _document: Subscription,
    _keep: Option<Task<()>>,
}

/// Teach the dock engine to rebuild an area from a saved layout.
fn register_areas(env: AreaEnv, cx: &mut App) {
    register_panel(cx, Area::PANEL, move |build, window, cx| {
        let saved = match &build.state().info {
            PanelInfo::Panel(saved) => saved.clone(),
            _ => Value::Null,
        };
        Arc::new(cx.new(|cx| Area::restore(env.clone(), &saved, window, cx)))
    });
}

/// Every editor type, in the order of the type menu.
fn editor_types() -> EditorTypes {
    EditorTypes::default()
        .with::<SourceEditor>()
        .with::<AnswerEditor>()
        .with::<FactsEditor>()
        .with::<SuggestionsEditor>()
        .with::<QueryEditor>()
        .with::<PreprocessingEditor>()
        .with::<TerminationEditor>()
        .with::<RunEditor>()
}

impl Workspace {
    /// `old_forms`: the text was kept before the language's forms changed.
    pub fn new(
        name: &str,
        source: &str,
        old_forms: bool,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Self {
        let checker = Module::start(CHECKER).map(Rc::new).ok();
        let document = cx.new(|cx| Document::new(name, source, checker.clone(), cx));
        let this = cx.weak_entity();
        // Deferred: an area may change while the workspace is being updated.
        let changed: Rc<dyn Fn(&mut App)> = Rc::new(move |cx| {
            let this = this.clone();
            cx.defer(move |cx| {
                let _ = this.update(cx, |this, cx| this.save_soon(cx));
            });
        });
        let _document = cx.observe(&document, |this, _, cx| {
            this.keep_soon(cx);
            // The strip says which checker reads the text.
            cx.notify();
        });
        let ctx = EditorCtx {
            document,
            checker,
            changed: changed.clone(),
        };
        let env = AreaEnv {
            ctx,
            types: Rc::new(editor_types()),
            changed,
        };
        register_areas(env.clone(), cx);
        let dock = cx.new(|cx| {
            let mut dock = DockArea::new("studio", None, window, cx).with_renderer(Rc::new(Skin));
            dock.set_min_panel_size(MIN_AREA, cx);
            // No tabs: an area dropped on the middle of another changes places with it.
            dock.set_single_panel_groups(true);
            dock
        });
        let layout = cx.subscribe(&dock, |this, _, event: &DockEvent, cx| {
            if matches!(event, DockEvent::LayoutChanged) {
                this.save_soon(cx);
            }
        });
        let mut this = Self {
            dock,
            env,
            _layout: layout,
            _save: None,
            kept: SharedString::new(source),
            kept_name: SharedString::new(name),
            notice: old_forms.then_some(OLD_FORMS),
            _document,
            _keep: None,
        };
        this.restore(window, cx);
        this
    }

    /// Every area, in the engine's layout order.
    pub(crate) fn areas(&self, cx: &App) -> Vec<Entity<Area>> {
        let dock = self.dock.read(cx);
        let Some(tree) = dock.layout(DockPlacement::Center) else {
            return Vec::new();
        };
        tree.panels()
            .filter_map(|id| {
                dock.panel(id)?
                    .as_any()
                    .downcast_ref::<Entity<Area>>()
                    .cloned()
            })
            .collect()
    }

    fn restore(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let restored = storage::load().is_some_and(|saved| {
            let loaded = self
                .dock
                .update(cx, |dock, cx| dock.load(saved, window, cx));
            loaded.is_ok() && !self.areas(cx).is_empty()
        });
        if restored {
            let kinds: Vec<_> = self
                .areas(cx)
                .iter()
                .map(|area| area.read(cx).kind())
                .collect();
            console::log_1(&format!("studio-ui: layout restored: {}", kinds.join(", ")).into());
        } else {
            self.default_layout(window, cx);
        }
    }

    /// Source on the left; on the right a short answer over the open goal's
    /// facts over the suggestions.
    pub(crate) fn default_layout(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let mut area = |kind| {
            let env = self.env.clone();
            cx.new(|cx| Area::new(env, kind, &Value::Null, window, cx))
        };
        let source = DockLayout::tabs().panel(area(SourceEditor::KIND));
        let right = DockLayout::v_split()
            .child(
                DockLayout::tabs().panel(area(AnswerEditor::KIND)),
                Some(px(110.)),
            )
            .child(
                DockLayout::tabs().panel(area(FactsEditor::KIND)),
                Some(px(220.)),
            )
            .child(
                DockLayout::tabs().panel(area(SuggestionsEditor::KIND)),
                Some(px(368.)),
            );
        let layout = DockLayout::h_split()
            .child(source, Some(px(800.)))
            .child(right, Some(px(480.)));
        self.dock
            .update(cx, |dock, cx| dock.set_center(layout, window, cx));
        console::log_1(&"studio-ui: default layout: source, answer, facts, suggestions".into());
    }

    pub(crate) fn save_soon(&mut self, cx: &mut Context<Self>) {
        self._save = Some(cx.spawn(async move |this, cx| {
            cx.background_executor().timer(SAVE_DELAY).await;
            let _ = this.update(cx, |this, cx| this.save(cx));
        }));
    }

    fn save(&mut self, cx: &mut Context<Self>) {
        storage::save(&self.dock.read(cx).dump(cx));
        let areas: Vec<String> = (self.areas(cx).iter())
            .map(|area| {
                let (area, at) = (area.read(cx), area.read(cx).bounds());
                let (x, y) = (at.origin.x.as_f32(), at.origin.y.as_f32());
                let (w, h) = (at.size.width.as_f32(), at.size.height.as_f32());
                format!("{} {x:.0},{y:.0} {w:.0}x{h:.0}", area.kind())
            })
            .collect();
        console::log_1(&format!("studio-ui: layout saved: {}", areas.join(" | ")).into());
    }

    /// Write the document's text to storage once it has stopped changing.
    fn keep_soon(&mut self, cx: &mut Context<Self>) {
        let document = self.env.ctx.document.read(cx);
        if *document.source() == self.kept && *document.name() == self.kept_name {
            return;
        }
        self._keep = Some(cx.spawn(async move |this, cx| {
            cx.background_executor().timer(SAVE_DELAY).await;
            let _ = this.update(cx, |this, cx| this.keep(cx));
        }));
    }

    fn keep(&mut self, cx: &mut Context<Self>) {
        let document = self.env.ctx.document.read(cx);
        let (name, text) = (document.name().clone(), document.source().clone());
        if text == self.kept && name == self.kept_name {
            return;
        }
        let message = match storage::save_text(&name, &text) {
            true => format!("studio-ui: document saved as {name} ({} bytes)", text.len()),
            false => "studio-ui: document not saved: the browser refused it".to_owned(),
        };
        console::log_1(&message.into());
        (self.kept, self.kept_name) = (text, name);
        if self.notice.take().is_some() {
            cx.notify();
        }
    }

    /// The choice of checker. It is here, over every area, because it is
    /// about the whole text and every area shows what the chosen one says:
    /// whatever is open, the strip tells whose answers are on screen.
    fn checker(&self, cx: &mut Context<Self>) -> impl IntoElement + use<> {
        let current = self.env.ctx.document.read(cx).checker();
        let choices = Checker::ALL.into_iter().enumerate().map(|(at, which)| {
            let document = self.env.ctx.document.clone();
            Button::new(("checker", at))
                .xsmall()
                .ghost()
                .compact()
                .label(which.label())
                .selected(which == current)
                .on_click(move |_, _, cx| {
                    document.update(cx, |document, cx| document.set_checker(which, cx));
                })
        });
        div()
            .id("checker")
            .flex()
            .flex_none()
            .items_center()
            .gap_x_1()
            .child(
                div()
                    .text_color(cx.theme().muted_foreground)
                    .child("Checker"),
            )
            .children(choices)
    }

    fn strip(&self, cx: &mut Context<Self>) -> impl IntoElement + use<> {
        div()
            .flex()
            .flex_none()
            .items_center()
            .h(px(22.))
            .px_2()
            .text_xs()
            .bg(cx.theme().title_bar)
            .border_b_1()
            .border_color(cx.theme().border)
            .gap_3()
            .child("Caffeine studio")
            .child(self.checker(cx))
            .children(
                (self.notice).map(|notice| div().text_color(cx.theme().warning).child(notice)),
            )
    }
}

impl Render for Workspace {
    fn render(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let root = div()
            .size_full()
            .flex()
            .flex_col()
            .bg(cx.theme().background)
            .text_color(cx.theme().foreground);
        self.on_commands(root, cx)
            .child(self.strip(cx))
            .child(div().flex_1().min_h_0().child(self.dock.clone()))
    }
}
