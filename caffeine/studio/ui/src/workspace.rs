//! The studio window: a thin strip over a tiling of areas. The tiling,
//! resizing, maximising and the saved shape come from the kit's dock engine;
//! the rule (one editor per area, no tabs) and the look are the studio's.

use std::{rc::Rc, sync::Arc, time::Duration};

use gpui_kit::{
    base::dock::{DockArea, DockEvent, DockLayout, DockPlacement, PanelInfo, register_panel},
    component::{
        ActiveTheme, Sizable,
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
    document::Document,
    editor::{Editor as _, EditorCtx, EditorTypes},
    facts::FactsEditor,
    module::{CHECKER, Module},
    preprocessing::PreprocessingEditor,
    query::QueryEditor,
    run::RunEditor,
    skin::Skin,
    source::SourceEditor,
    storage::{self, Keeper, Kept},
    suggestions::SuggestionsEditor,
};

/// A change of layout or text is written to storage once it has been quiet this long.
const SAVE_DELAY: Duration = Duration::from_millis(300);

/// The document is written at least this often while it differs from what
/// storage has: during unbroken typing, and again after a refusal. Storage
/// is looked at as often for what another page wrote.
const KEEP_EVERY: Duration = Duration::from_secs(2);

/// The least an area can be dragged to: narrow, and its header alone in height.
const MIN_AREA: Size<Pixels> = size(px(48.), HEADER_HEIGHT);

pub struct Workspace {
    pub(crate) dock: Entity<DockArea>,
    pub(crate) env: AreaEnv,
    _layout: Subscription,
    _save: Option<Task<()>>,
    /// Writes the document to storage; shared with the page's own
    /// listener for being hidden, which has no other way to it.
    keeper: Rc<Keeper>,
    /// How the last attempt to keep the document went.
    kept: Kept,
    _document: Subscription,
    _keep: Option<Task<()>>,
    _keep_often: Task<()>,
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
        .with::<RunEditor>()
}

impl Workspace {
    pub fn new(name: &str, source: &str, window: &mut Window, cx: &mut Context<Self>) -> Self {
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
        let keeper = Rc::new(Keeper::new(name, source));
        let _document = cx.observe(&document, |this, document, cx| {
            let document = document.read(cx);
            this.keeper.want(document.name(), document.source());
            this.keep_soon(cx);
            cx.notify();
        });
        let hidden = keeper.clone();
        storage::on_hidden(move || {
            hidden.keep();
        });
        let _keep_often = cx.spawn(async move |this, cx| {
            loop {
                cx.background_executor().timer(KEEP_EVERY).await;
                if this.update(cx, |this, cx| this.keep(cx)).is_err() {
                    break;
                }
            }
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
            keeper,
            kept: Kept::Same,
            _document,
            _keep: None,
            _keep_often,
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
                Some(px(150.)),
            )
            .child(
                DockLayout::tabs().panel(area(FactsEditor::KIND)),
                Some(px(330.)),
            )
            .child(
                DockLayout::tabs().panel(area(SuggestionsEditor::KIND)),
                Some(px(218.)),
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
        self._keep = Some(cx.spawn(async move |this, cx| {
            cx.background_executor().timer(SAVE_DELAY).await;
            let _ = this.update(cx, |this, cx| this.keep(cx));
        }));
    }

    fn keep(&mut self, cx: &mut Context<Self>) {
        let kept = self.keeper.keep();
        self.kept_as(kept, cx);
    }

    /// Note how keeping the document went. Only a write that happened
    /// tells of one that was refused or held back having come right.
    fn kept_as(&mut self, kept: Kept, cx: &mut Context<Self>) {
        let said = match kept {
            // Nothing is left to write, so nothing is refused or held back.
            Kept::Same if matches!(self.kept, Kept::Elsewhere | Kept::Refused) => Kept::Saved,
            Kept::Same => return,
            kept => kept,
        };
        if kept == Kept::Saved {
            let document = self.env.ctx.document.read(cx);
            let (name, bytes) = (document.name(), document.source().len());
            console::log_1(&format!("studio-ui: document saved as {name} ({bytes} bytes)").into());
        }
        if said != self.kept {
            let message = match said {
                Kept::Refused => "studio-ui: document not saved: the browser refused it",
                Kept::Elsewhere => "studio-ui: document not saved: another page has saved one",
                _ => "studio-ui: document is being saved again",
            };
            console::log_1(&message.into());
            self.kept = said;
            cx.notify();
        }
    }

    /// Another page's document is given up for this one.
    fn keep_mine(&mut self, cx: &mut Context<Self>) {
        let kept = self.keeper.insist();
        self.kept_as(kept, cx);
    }

    /// This page's document is given up for the one another page saved.
    /// It goes in as one edit, so undo here brings this page's text back.
    fn load_theirs(&mut self, cx: &mut Context<Self>) {
        let Some((text, name)) = self.keeper.adopt() else {
            return self.keep_mine(cx);
        };
        let name = name.unwrap_or_else(|| self.env.ctx.document.read(cx).name().to_string());
        let document = self.env.ctx.document.clone();
        document.update(cx, |document, cx| document.load(&name, text.into(), cx));
        self.kept_as(Kept::Saved, cx);
    }

    /// One line across the window that says something the user has to
    /// know or decide, with what can be done about it.
    fn notice(
        &self,
        said: String,
        choices: Vec<Button>,
        cx: &mut Context<Self>,
    ) -> impl IntoElement + use<> {
        let theme = cx.theme();
        div()
            .flex()
            .flex_none()
            .items_center()
            .min_h(px(26.))
            .px_2()
            .gap_2()
            .text_xs()
            .bg(theme.warning.opacity(0.18))
            .border_b_1()
            .border_color(theme.border)
            .child(div().flex_1().min_w_0().child(said))
            .children(choices)
    }

    /// What has to be said about keeping the document and replacing it.
    fn notices(&self, cx: &mut Context<Self>) -> Vec<AnyElement> {
        let mut notices = Vec::new();
        let choice = |id: &'static str, label: &'static str| Button::new(id).xsmall().label(label);
        match self.kept {
            Kept::Elsewhere => {
                let said = "Another tab has saved a different text. This tab has stopped saving, \
                            so as not to write over it."
                    .to_owned();
                let mine = cx.listener(|this, _, _, cx| this.keep_mine(cx));
                let theirs = cx.listener(|this, _, _, cx| this.load_theirs(cx));
                let choices = vec![
                    choice("keep-mine", "Keep this text").on_click(mine),
                    choice("load-theirs", "Load the other").on_click(theirs),
                ];
                notices.push(self.notice(said, choices, cx).into_any_element());
            }
            Kept::Refused => {
                let every = KEEP_EVERY.as_secs();
                let said = format!(
                    "Not saved: the browser refused to store the text (its storage may be full). \
                     Trying again every {every} seconds."
                );
                let again = cx.listener(|this, _, _, cx| this.keep(cx));
                let choices = vec![choice("keep-again", "Try now").on_click(again)];
                notices.push(self.notice(said, choices, cx).into_any_element());
            }
            Kept::Same | Kept::Saved => {}
        }
        let document = self.env.ctx.document.read(cx);
        if let Some(offer) = document.offered() {
            let lines = document.source().lines().count();
            let said = format!(
                "{} would replace the text here, {} ({lines} lines). Undo brings it back; \
                 after a reload \"Bring back replaced text\" in the Area menu does.",
                offer.what,
                document.title()
            );
            let answer = |take| {
                cx.listener(move |this, _, _, cx| {
                    let document = this.env.ctx.document.clone();
                    document.update(cx, |document, cx| document.answer(take, cx));
                })
            };
            let choices = vec![
                choice("replace", "Replace it")
                    .primary()
                    .on_click(answer(true)),
                choice("keep-text", "Cancel").on_click(answer(false)),
            ];
            notices.push(self.notice(said, choices, cx).into_any_element());
        }
        notices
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
            .children(self.notices(cx))
            .child(div().flex_1().min_h_0().child(self.dock.clone()))
    }
}
