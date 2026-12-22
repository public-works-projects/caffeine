//! The studio's theme: Monokai Night, in the kit's theme format.

use gpui_kit::{
    App,
    component::{Theme, ThemeMode, ThemeRegistry},
};

const THEMES: &str = include_str!("../themes/monokai-night.json");
const NAME: &str = "Monokai Night";

/// Load the theme and make it the one every window uses.
pub fn apply(ui_font: &'static str, source_font: &'static str, cx: &mut App) {
    Theme::change(ThemeMode::Dark, None, cx);
    let loaded = ThemeRegistry::global_mut(cx).load_themes_from_str(THEMES);
    let config = ThemeRegistry::global(cx).themes().get(NAME).cloned();
    if let Err(error) = loaded {
        web_sys::console::error_1(&format!("studio-ui: theme not loaded: {error}").into());
    }
    Theme::update(cx, |theme| {
        if let Some(config) = &config {
            theme.apply_config(config);
        }
        theme.font_family = ui_font.into();
        theme.mono_font_family = source_font.into();
    });
    let name = Theme::global(cx).theme_name().clone();
    web_sys::console::log_1(&format!("studio-ui: theme: {name}").into());
}
