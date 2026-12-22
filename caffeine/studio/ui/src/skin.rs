//! The studio's appearance for the kit's dock engine: areas and nothing else.
//! No tab bar is drawn; an area is dragged by its own header.

use std::rc::Rc;

use gpui_kit::{
    AnyElement, App, Empty, Window,
    base::dock::{DockAreaRenderer, DropIndicator, TabGroupContext, TabGroupRenderer},
    component::ActiveTheme,
    div,
    prelude::*,
};

pub struct Skin;

impl DockAreaRenderer for Skin {
    fn tab_group_renderer(&self) -> Rc<dyn TabGroupRenderer> {
        Rc::new(NoTabs)
    }
}

/// Each group holds one area, and the area draws its own header.
struct NoTabs;

impl TabGroupRenderer for NoTabs {
    fn render_tab_bar(&self, _: &TabGroupContext, _: &mut Window, _: &mut App) -> AnyElement {
        Empty.into_any_element()
    }

    /// Where a dragged area would land: a half of this one to split it, or
    /// all of it to change places with it.
    fn render_drop_indicator(
        &self,
        drop: DropIndicator,
        _: &mut Window,
        cx: &mut App,
    ) -> Option<AnyElement> {
        let (at, theme) = (drop.to(), cx.theme());
        let mark = div()
            .absolute()
            .left(at.origin().x)
            .top(at.origin().y)
            .w(at.size().width)
            .h(at.size().height)
            .bg(theme.primary.opacity(0.25))
            .border_1()
            .border_color(theme.primary);
        Some(mark.into_any_element())
    }
}
