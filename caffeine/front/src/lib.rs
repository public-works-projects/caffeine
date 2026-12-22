#![forbid(unsafe_code)]

mod assumptions;
mod diagnostics;
mod elaborate;
mod termination;
mod trace;
mod warnings;
pub use warnings::warnings;
pub mod parser;
pub mod service;
pub mod session;

/// Format a source error with its location and the relevant line of text.
pub fn diagnostic(path: &str, source: &str, err: caffeine_kernel::syntax::Error) -> String {
    let (line, col) = (err.pos.line, err.pos.column);
    let mut message = format!("{path}:{line}:{col}: error: {}", err.message);
    let source = source.replace("\r\n", "\n").replace('\r', "\n");
    if let Some(text) = source.lines().nth(line.saturating_sub(1)) {
        let pad: String = text
            .chars()
            .take(col.saturating_sub(1))
            .map(|c| if c == '\t' { c } else { ' ' })
            .collect();
        message.push_str(&format!("\n  | {text}\n  | {pad}^"));
    }
    message
}
