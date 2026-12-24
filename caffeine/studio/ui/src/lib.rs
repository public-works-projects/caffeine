#![cfg(target_family = "wasm")]
#![forbid(unsafe_code)]

//! The interface module: a GPUI window that sends source text to the Caffeine
//! worker and renders its reply. It holds no language logic.

mod answer;
mod area;
mod cases;
mod commands;
mod controls;
mod document;
mod editor;
mod evidence;
mod examples;
mod facts;
mod focus;
mod icons;
mod layout;
mod module;
mod preprocessing;
mod query;
mod readout;
mod recursion;
mod reply;
mod run;
mod skin;
mod solver;
mod source;
mod steps;
mod storage;
mod suggestion;
mod suggestions;
// The search for measures is not Steps' and its view is in no menu: the
// file is kept until it is decided what of it Steps is to have.
#[allow(dead_code)]
mod termination;
mod theme;
mod tokens;
mod trace;
mod workspace;

use std::{borrow::Cow, rc::Rc};

use gpui_kit::{
    web::{WebBackendPreference, WebPlatform},
    *,
};
use wasm_bindgen::prelude::*;

/// The name of a text that came from no example.
const UNTITLED: &str = "untitled.caf";

/// The face of labels, menus and headers. It has one upright weight here and
/// lacks some signs, the arrows among them; those come from the fallback.
const UI_FONT: &str = "Selawik";

/// The monospace face of the source pane and of quoted statements.
const SOURCE_FONT: &str = "Source Code Pro";

/// The example source, for the `?selftest` mode of start.js.
#[wasm_bindgen]
pub fn example_source() -> String {
    examples::ALL[examples::first()].2.to_owned()
}

/// Open the studio on `source`; without one, on the text kept from the last
/// visit; without that, on the example.
#[wasm_bindgen]
pub fn run(source: Option<String>) {
    let kept = || {
        let (kept, old, name) = storage::load_text()?;
        let age = if old {
            ", kept before the language changed"
        } else {
            ""
        };
        let message = format!("studio-ui: document restored ({} bytes{age})", kept.len());
        web_sys::console::log_1(&message.into());
        Some((kept, old, name.unwrap_or_else(|| UNTITLED.to_owned())))
    };
    let (source, old, name) = match source {
        Some(source) => (source, false, UNTITLED.to_owned()),
        None => kept().unwrap_or_else(|| {
            let (_, file, text) = examples::ALL[examples::first()];
            (text.to_owned(), false, file.to_owned())
        }),
    };
    storage::forget_checkers();
    platform::web_init();
    let platform = Rc::new(WebPlatform::new_with_backend(
        false,
        WebBackendPreference::WebGpu,
    ));

    Application::with_platform(platform).run(move |cx| {
        cx.text_system()
            .add_fonts(vec![
                Cow::Borrowed(include_bytes!("../../fonts/Selawik-Regular.ttf")),
                // GPUI Web hard-wires its last-resort family to IBM Plex Sans
                // and panics when a family resolves to nothing, so that face
                // stays bundled though no text is set in it by name.
                Cow::Borrowed(include_bytes!("../../fonts/IBMPlexSans-Regular.ttf")),
                Cow::Borrowed(include_bytes!("../../fonts/SourceCodePro-Regular.otf")),
                Cow::Borrowed(include_bytes!("../../fonts/SourceCodePro-It.otf")),
                Cow::Borrowed(include_bytes!("../../fonts/SourceCodePro-Bold.otf")),
                // GPUI falls back to this family for glyphs the others lack.
                Cow::Borrowed(include_bytes!("../../fonts/DejaVuSansMono.ttf")),
            ])
            .expect("load the bundled fonts");
        gpui_kit::init(cx);
        commands::bind_keys(cx);
        theme::apply(UI_FONT, SOURCE_FONT, cx);

        gpui_kit::open_window(WindowOptions::default(), cx, move |window, cx| {
            cx.new(|cx| workspace::Workspace::new(&name, &source, old, window, cx))
        })
        .detach_and_log_err(cx);
    });
}
