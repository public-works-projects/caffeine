//! Measure Caffeine source files and parsed functions in physical lines.
use std::collections::BTreeSet;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::{env, fs};
use tree_sitter::{Language, Parser};

#[cfg(test)]
mod tests;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    File,
    Function,
}

#[derive(Debug, PartialEq)]
struct Limits {
    kind: Kind,
    target: usize,
    review: usize,
    maximum: usize,
}

const SOURCE: Limits = Limits {
    kind: Kind::File,
    target: 300,
    review: 400,
    maximum: 600,
};
const TRUSTED: Limits = Limits {
    review: 300,
    ..SOURCE
};
const FUNCTION: Limits = Limits {
    kind: Kind::Function,
    target: 40,
    review: 60,
    maximum: 100,
};

/// Sources of ours that stand outside `caffeine`. A missing one is an error.
const EXTRA_SOURCES: [&str; 6] = [
    "src/smt/caffeine_hooks.h",
    "src/smt/caffeine_arithmetic.h",
    "src/ast/caffeine_preprocess.h",
    "src/math/lp/caffeine_hnf.h",
    "src/math/lp/caffeine_hnf_capture.h",
    ".github/workflows/caffeine.yml",
];
const EXPECTED: &str = "caffeine/trusted/proofs/src/lib.rs";

const FUNCTIONS: [&str; 11] = [
    "function_item",
    "function_definition",
    "closure_expression",
    "lambda_expression",
    "lambda",
    "function_declaration",
    "function_expression",
    "method_definition",
    "arrow_function",
    "generator_function_declaration",
    "generator_function",
];

impl Limits {
    fn classify(&self, length: usize) -> &'static str {
        match length {
            _ if length > self.maximum => "error",
            _ if length >= self.review => "review",
            _ if length > self.target => "above target",
            _ => "ok",
        }
    }
}

/// Where something starts, and how many lines it has.
#[derive(Debug, PartialEq)]
struct Span {
    limits: &'static Limits,
    line: usize,
    length: usize,
}

fn git(root: &Path, args: &[&str]) -> Result<String> {
    let output = Command::new("git").args(args).current_dir(root).output()?;
    if !output.status.success() {
        let said = String::from_utf8_lossy(&output.stderr);
        return Err(format!("git {args:?}: {said}").into());
    }
    Ok(String::from_utf8(output.stdout)?)
}

fn tracked(root: &Path) -> Result<BTreeSet<PathBuf>> {
    let mut args = vec!["ls-files", "-z", "--", "caffeine"];
    args.extend(EXTRA_SOURCES);
    let listed = git(root, &args)?;
    let names = listed.split('\0').filter(|name| !name.is_empty());
    let mut paths: BTreeSet<_> = names.map(PathBuf::from).collect();
    for expected in EXTRA_SOURCES.into_iter().chain([EXPECTED]) {
        if !paths.contains(Path::new(expected)) {
            return Err(format!("missing expected source {expected}").into());
        }
    }
    paths.retain(|path| suffix(path) != "lock" && !path.ends_with(".gitignore"));
    Ok(paths)
}

fn suffix(path: &Path) -> &str {
    path.extension().and_then(|one| one.to_str()).unwrap_or("")
}

fn grammar(path: &Path) -> Option<Language> {
    Some(match suffix(path) {
        "rs" => tree_sitter_rust::LANGUAGE.into(),
        "js" => tree_sitter_javascript::LANGUAGE.into(),
        "cpp" | "h" => tree_sitter_cpp::LANGUAGE.into(),
        "py" => tree_sitter_python::LANGUAGE.into(),
        "sh" => tree_sitter_bash::LANGUAGE.into(),
        _ => return None,
    })
}

// What was found before an error stays in the list.
fn functions(path: &Path, source: &[u8], found: &mut Vec<Span>) -> Result<()> {
    let Some(grammar) = grammar(path) else {
        return Ok(());
    };
    let mut parser = Parser::new();
    parser.set_language(&grammar)?;
    let tree = parser.parse(source, None).ok_or("the parser gave up")?;
    let mut stack = vec![tree.root_node()];
    while let Some(node) = stack.pop() {
        let line = node.start_position().row + 1;
        if node.is_error() || node.is_missing() {
            let (path, kind) = (path.display(), node.kind());
            let message = format!("{path}:{line} cannot measure invalid {kind} syntax");
            return Err(message.into());
        }
        if node.is_named() && FUNCTIONS.contains(&node.kind()) {
            found.push(Span {
                limits: &FUNCTION,
                line,
                length: node.end_position().row + 2 - line,
            });
        }
        let children: Vec<_> = node.children(&mut tree.walk()).collect();
        stack.extend(children.into_iter().rev());
    }
    Ok(())
}

// The first bytes tell a bundled binary font from text and licenses. A NUL or
// an unusual suffix alone must never exempt a source file.
fn is_font(path: &Path, source: &[u8]) -> bool {
    let named = matches!(suffix(path).to_ascii_lowercase().as_str(), "otf" | "ttf");
    let signed = source.starts_with(b"OTTO") || source.starts_with(b"\0\x01\0\0");
    named && signed && source.iter().take(12).any(|&byte| byte == 0)
}

fn measure(path: &Path, source: &[u8], found: &mut Vec<Span>) -> Result<()> {
    if is_font(path, source) {
        return Ok(());
    }
    let ends = source.iter().filter(|&&byte| byte == b'\n').count();
    let open = !source.is_empty() && !source.ends_with(b"\n");
    let trusted = path.starts_with("caffeine/trusted");
    found.push(Span {
        limits: if trusted { &TRUSTED } else { &SOURCE },
        line: 1,
        length: ends + usize::from(open),
    });
    functions(path, source, found)
}

/// Report all that is longer than its target. Whether nothing is too long.
fn check(root: &Path, paths: &BTreeSet<PathBuf>, out: &mut impl Write) -> Result<bool> {
    let mut good = true;
    // Of the files, then of the functions: how many, and the longest.
    let mut seen = [(0, 0); 2];
    for path in paths {
        let mut found = vec![];
        let measured = measure(path, &fs::read(root.join(path))?, &mut found);
        for span in found {
            let limits = span.limits;
            let kind = match limits.kind {
                Kind::File => "file",
                Kind::Function => "function",
            };
            let (count, longest) = &mut seen[limits.kind as usize];
            *count += 1;
            *longest = span.length.max(*longest);
            let level = limits.classify(span.length);
            if level == "ok" {
                continue;
            }
            good &= level != "error";
            let (path, Span { line, length, .. }) = (path.display(), &span);
            let maximum = limits.maximum;
            writeln!(
                out,
                "{path}:{line} {kind} spans {length} lines ({level}, maximum {maximum})"
            )?;
        }
        measured?;
    }
    for (kind, (count, longest)) in ["file", "function"].into_iter().zip(seen) {
        writeln!(out, "Measured {count} {kind}s, longest {longest} lines")?;
    }
    Ok(good)
}

fn run() -> Result<bool> {
    let top = git(&env::current_dir()?, &["rev-parse", "--show-toplevel"])?;
    let root = PathBuf::from(top.trim_end_matches('\n'));
    check(&root, &tracked(&root)?, &mut io::stdout().lock())
}

fn main() -> ExitCode {
    match run() {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
