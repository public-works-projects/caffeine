//! What the area commands do to the workspace.

use gpui_kit::{
    base::{
        Placement,
        dock::{DockPlacement, NodeId, PanelId},
    },
    prelude::*,
    *,
};
use web_sys::console;

use crate::{
    area::Area,
    commands::{self as command, Direction, neighbour},
    storage,
    workspace::Workspace,
};

fn log(message: String) {
    console::log_1(&format!("studio-ui: {message}").into());
}

fn panel_id(area: &Entity<Area>) -> PanelId {
    PanelId::from(area.entity_id())
}

impl Workspace {
    /// The area holding the keyboard focus, or the first when none does.
    fn active(&self, window: &Window, cx: &App) -> Option<Entity<Area>> {
        let areas = self.areas(cx);
        let active = areas
            .iter()
            .find(|area| area.read(cx).is_active(window, cx));
        active.or(areas.first()).cloned()
    }

    fn node_of(&self, area: &Entity<Area>, cx: &App) -> Option<NodeId> {
        self.dock
            .read(cx)
            .layout(DockPlacement::Center)?
            .find_panel_node(panel_id(area))
    }

    /// Divide the active area, putting a second view of the same editor type
    /// on the given side of it.
    fn split(&mut self, side: Placement, window: &mut Window, cx: &mut Context<Self>) {
        let Some(area) = self.active(window, cx) else {
            return;
        };
        let (kind, saved) = (area.read(cx).kind(), area.read(cx).editor().save(cx));
        let env = self.env.clone();
        let twin = cx.new(|cx| Area::new(env, kind, &saved, window, cx));
        self.dock.update(cx, |dock, cx| {
            dock.set_zoomed_out(window, cx);
            let node = dock
                .layout(DockPlacement::Center)
                .and_then(|tree| tree.find_panel_node(panel_id(&area)));
            let Some(node) = node else {
                return;
            };
            // The engine can only split with a panel it already holds.
            dock.add_panel(twin.clone(), DockPlacement::Center, None, window, cx);
            dock.split_at(node, panel_id(&twin), side, window, cx);
        });
        twin.focus_handle(cx).focus(window, cx);
        log(format!("split {side:?}: {} areas", self.areas(cx).len()));
    }

    fn close(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let areas = self.areas(cx);
        let Some(area) = self.active(window, cx).filter(|_| areas.len() > 1) else {
            return log("the last area cannot be closed".to_owned());
        };
        let kind = area.read(cx).kind();
        self.dock.update(cx, |dock, cx| {
            dock.set_zoomed_out(window, cx);
            dock.remove_panel(area, window, cx);
        });
        log(format!(
            "closed a {kind} area: {} areas",
            self.areas(cx).len()
        ));
    }

    fn toggle_maximise(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let Some(node) = self
            .active(window, cx)
            .and_then(|area| self.node_of(&area, cx))
        else {
            return;
        };
        let maximised = self.dock.update(cx, |dock, cx| {
            match dock.is_zoomed() {
                true => dock.set_zoomed_out(window, cx),
                false => dock.set_zoomed_in(node, window, cx),
            }
            dock.is_zoomed()
        });
        log(format!("maximised: {maximised}"));
    }

    fn focus_towards(&mut self, direction: Direction, window: &mut Window, cx: &mut Context<Self>) {
        let areas = self.areas(cx);
        let Some(from) = self.active(window, cx) else {
            return;
        };
        let others: Vec<_> = areas.iter().filter(|area| **area != from).collect();
        let bounds: Vec<_> = others.iter().map(|area| area.read(cx).bounds()).collect();
        let Some(target) =
            neighbour(from.read(cx).bounds(), &bounds, direction).map(|ix| others[ix])
        else {
            return log(format!("focus {direction:?}: no area there"));
        };
        target.focus_handle(cx).focus(window, cx);
        let (kind, at) = (target.read(cx).kind(), target.read(cx).bounds().origin);
        log(format!(
            "focus {direction:?}: {kind} area at {:.0},{:.0}",
            at.x.as_f32(),
            at.y.as_f32()
        ));
    }

    fn next_editor_type(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let Some(area) = self.active(window, cx) else {
            return;
        };
        let next = self.env.types.after(area.read(cx).kind()).kind;
        area.update(cx, |area, cx| area.show(next, window, cx));
        log(format!("editor type: {next}"));
    }

    /// Exchange the editors of the active area and the next one in layout
    /// order. The focus travels with the editor.
    fn swap_with_next(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let areas = self.areas(cx);
        let Some(from) = self.active(window, cx).filter(|_| areas.len() > 1) else {
            return;
        };
        let at = areas.iter().position(|area| *area == from).unwrap_or(0);
        let next = &areas[(at + 1) % areas.len()];
        let (mine, theirs) = (
            from.read(cx).editor().clone(),
            next.read(cx).editor().clone(),
        );
        log(format!("swapped {} with {}", mine.kind(), theirs.kind()));
        from.update(cx, |area, cx| area.set_editor(theirs, cx));
        next.update(cx, |area, cx| area.set_editor(mine, cx));
        self.save_soon(cx);
    }

    fn reset(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        storage::clear();
        self.dock
            .update(cx, |dock, cx| dock.set_zoomed_out(window, cx));
        self.default_layout(window, cx);
        if let Some(first) = self.areas(cx).first() {
            first.focus_handle(cx).focus(window, cx);
        }
        log("layout reset".to_owned());
    }

    /// Put the bundled example in place of the text. Every Source view takes
    /// it as one edit, so undo there brings the replaced text back.
    fn load_example(&mut self, cx: &mut Context<Self>) {
        let document = self.env.ctx.document.clone();
        document.update(cx, |document, cx| {
            document.set_source(crate::EXAMPLE.into(), cx)
        });
        log("example loaded: twice".to_owned());
    }

    /// Attach every area command to the window's root element.
    pub(crate) fn on_commands(&self, root: Div, cx: &mut Context<Self>) -> Div {
        use Direction::{Down, Left, Right, Up};
        root.on_action(
            cx.listener(|this, _: &command::SplitRight, w, cx| this.split(Placement::Right, w, cx)),
        )
        .on_action(
            cx.listener(|this, _: &command::SplitDown, w, cx| this.split(Placement::Bottom, w, cx)),
        )
        .on_action(cx.listener(|this, _: &command::CloseArea, w, cx| this.close(w, cx)))
        .on_action(
            cx.listener(|this, _: &command::ToggleMaximise, w, cx| this.toggle_maximise(w, cx)),
        )
        .on_action(
            cx.listener(|this, _: &command::FocusLeft, w, cx| this.focus_towards(Left, w, cx)),
        )
        .on_action(
            cx.listener(|this, _: &command::FocusRight, w, cx| this.focus_towards(Right, w, cx)),
        )
        .on_action(cx.listener(|this, _: &command::FocusUp, w, cx| this.focus_towards(Up, w, cx)))
        .on_action(
            cx.listener(|this, _: &command::FocusDown, w, cx| this.focus_towards(Down, w, cx)),
        )
        .on_action(
            cx.listener(|this, _: &command::NextEditorType, w, cx| this.next_editor_type(w, cx)),
        )
        .on_action(cx.listener(|this, _: &command::SwapWithNext, w, cx| this.swap_with_next(w, cx)))
        .on_action(cx.listener(|this, _: &command::ResetLayout, w, cx| this.reset(w, cx)))
        .on_action(cx.listener(|this, _: &command::LoadExample, _, cx| this.load_example(cx)))
    }
}
