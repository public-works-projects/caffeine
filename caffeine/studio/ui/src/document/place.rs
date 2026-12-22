//! The document's focus: the proof and arm the source cursor is in. The
//! outline it is looked up in is asked of the checker's worker for every
//! text, without waiting for a pause in typing.

use gpui_kit::{Context, EntityId, Task};
use web_sys::console;

use super::Document;
use crate::{
    focus::{self, Focus, Outline},
    module::Ask,
};

#[derive(Default)]
pub(super) struct Place {
    outline: Outline,
    /// The revision of the text the outline is of.
    outlined: Option<u64>,
    /// Where the cursor of the source editor last used is, in bytes.
    cursor: usize,
    /// The source editor that said so.
    view: Option<EntityId>,
    focus: Option<Focus>,
    /// The outline in flight. Replacing it abandons the older request.
    _outline: Option<Task<()>>,
}

impl Document {
    /// What the views of one proof or one case are to show. It stays while
    /// the cursor is outside every proof and while the text does not parse.
    pub fn focus(&self) -> Option<&Focus> {
        self.place.focus.as_ref()
    }

    /// The source editor whose cursor the focus follows.
    pub fn cursor_view(&self) -> Option<EntityId> {
        self.place.view
    }

    /// Told by the source editor `view` where its cursor is.
    pub fn set_cursor(&mut self, view: EntityId, offset: usize, cx: &mut Context<Self>) {
        self.place.view = Some(view);
        self.place.cursor = offset;
        self.refocus(cx);
    }

    /// Ask for the outline of the text as it stands.
    pub(super) fn outline(&mut self, cx: &mut Context<Self>) {
        let Some(checker) = self.checker.clone() else {
            return;
        };
        let (source, revision) = self.text();
        let reply = checker.request(Ask::Outline, &source);
        self.place._outline = Some(cx.spawn(async move |this, cx| {
            let Ok(Ok(json)) = reply.await else {
                return;
            };
            let _ = this.update(cx, |this, cx| {
                if let Some(outline) = Outline::parse(&json) {
                    this.place.outline = outline;
                    this.place.outlined = Some(revision);
                    this.refocus(cx);
                }
            });
        }));
    }

    /// Look the cursor up, once the outline is of the text it is in.
    fn refocus(&mut self, cx: &mut Context<Self>) {
        if self.place.outlined != Some(self.revision) {
            return;
        }
        let Some(found) = focus::at(&self.place.outline, self.place.cursor) else {
            return;
        };
        let before = self.place.focus.as_ref();
        if before == Some(&found) {
            return;
        }
        if !before.is_some_and(|before| before.same_place(&found)) {
            console::log_1(&format!("studio-ui: focus: {}", found.label()).into());
        }
        self.place.focus = Some(found);
        cx.notify();
    }
}
