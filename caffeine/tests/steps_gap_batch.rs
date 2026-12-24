#![forbid(unsafe_code)]

// Build this adapter against each checkout's caffeine-steps crate.
// A JSON string containing one full source goes in and a verdict goes out.
use std::io::{self, BufRead, Write};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let stdout = io::stdout();
    let mut output = io::BufWriter::new(stdout.lock());
    for line in io::stdin().lock().lines() {
        let source: String = serde_json::from_str(&line?)?;
        let report: serde_json::Value =
            serde_json::from_str(&caffeine_steps::check_source(&source, source.len()))?;
        serde_json::to_writer(&mut output, &report)?;
        writeln!(output)?;
    }
    Ok(())
}
