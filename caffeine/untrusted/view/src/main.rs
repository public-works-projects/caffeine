#![forbid(unsafe_code)]

use caffeine_view::MAX_SOURCE_BYTES;
use serde_json::Value;
use std::{
    env,
    fs::File,
    io::{self, Read},
    path::Path,
    process::ExitCode,
};

const HELP: &str = "\
Usage:
  caffeine FILE                check the file
  caffeine --cursor BYTE FILE  the same as JSON, with what is known at this byte
  caffeine --record FILE       print the replay record of a checked file
  caffeine --help              print this

It ends with
  0  if everything is checked, or the record is printed
  1  if something is not checked, or there is no record
  2  if the file cannot be read, or the arguments are wrong";

fn read(path: &Path) -> io::Result<String> {
    let mut bytes = Vec::new();
    File::open(path)?
        .take(MAX_SOURCE_BYTES as u64 + 1)
        .read_to_end(&mut bytes)?;
    if bytes.len() > MAX_SOURCE_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("Caffeine accepts at most {MAX_SOURCE_BYTES} bytes"),
        ));
    }
    String::from_utf8(bytes).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
}

fn main() -> ExitCode {
    let args = env::args_os().skip(1).collect::<Vec<_>>();
    let (path, cursor) = match args.as_slice() {
        [flag] if flag == "--help" || flag == "-h" => {
            println!("{HELP}");
            return ExitCode::SUCCESS;
        }
        [path] => (path, None),
        [flag, path] if flag == "--record" => return record(Path::new(path)),
        [flag, offset, path] if flag == "--cursor" => {
            let Some(byte) = offset.to_str().and_then(|s| s.parse::<usize>().ok()) else {
                return usage();
            };
            (path, Some(byte))
        }
        _ => return usage(),
    };
    let source = match read(Path::new(path)) {
        Ok(source) => source,
        Err(e) => return unreadable(Path::new(path), &e),
    };
    let json = caffeine_view::check_source(&source, cursor.unwrap_or(source.len()));
    let reply: Value = serde_json::from_str(&json).expect("a reply");
    if cursor.is_some() {
        println!("{json}");
    } else {
        display(&path.to_string_lossy(), &source, &reply);
    }
    if reply["checked"] == true {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn record(path: &Path) -> ExitCode {
    let source = match read(path) {
        Ok(source) => source,
        Err(e) => return unreadable(path, &e),
    };
    match caffeine_view::record_source(&source) {
        Ok(record) => {
            print!("{record}");
            ExitCode::SUCCESS
        }
        Err(why) => {
            eprintln!("{}: {why}", path.to_string_lossy());
            ExitCode::FAILURE
        }
    }
}

fn unreadable(path: &Path, why: &io::Error) -> ExitCode {
    eprintln!("{}: {why}", path.to_string_lossy());
    ExitCode::from(2)
}

fn usage() -> ExitCode {
    eprintln!("{HELP}");
    ExitCode::from(2)
}

fn display(path: &str, source: &str, reply: &Value) {
    let refusal = |status: &Value, error: &Value| {
        let message = error["message"].as_str().unwrap();
        let offset = error["span"]["start"].as_u64().unwrap() as usize;
        let prefix = source[..offset].trim_start_matches('\u{feff}');
        let prefix = prefix.replace("\r\n", "\n").replace('\r', "\n");
        let line = prefix.matches('\n').count() + 1;
        let col = prefix.rsplit('\n').next().unwrap().chars().count() + 1;
        let status = capital(status.as_str().unwrap());
        eprintln!("{path}:{line}:{col}: {status}: {message}");
    };
    for hint in reply["hints"].as_array().into_iter().flatten() {
        refusal(&"hint".into(), hint);
    }
    if !reply["error"].is_null() {
        refusal(&reply["status"], &reply["error"]);
        for proof in reply["proofs"].as_array().unwrap() {
            if !proof["error"].is_null() && proof["error"] != reply["error"] {
                refusal(&proof["status"], &proof["error"]);
            }
            if proof["checked"] == true {
                eprintln!("{}: checked", proof["spec"].as_str().unwrap());
                let specs = reply["specs"].as_array().unwrap();
                let spec = specs
                    .iter()
                    .find(|spec| spec["proof_span"] == proof["span"]);
                if let Some(names) = spec.and_then(assumes) {
                    eprintln!("  Assumes {names}");
                }
            }
            if let Some(waits) = proof["waits"].as_array() {
                let waits: Vec<_> = waits.iter().filter_map(Value::as_str).collect();
                let name = proof["spec"].as_str().unwrap();
                eprintln!(
                    "{name}: all lines hold; waits for {}: no finished proof of that can be used here",
                    waits.join(", ")
                );
            }
        }
        for name in reply["not_started"].as_array().into_iter().flatten() {
            eprintln!("{}: not started, it has no proof", name.as_str().unwrap());
        }
        for meaning in reply["defined"].as_array().into_iter().flatten() {
            eprintln!("{}", defined(meaning));
        }
        if !reply["stopped"].is_null() && reply["stopped"] != reply["error"] {
            refusal(&"invalid".into(), &reply["stopped"]);
        }
        return;
    }
    for meaning in reply["defined"].as_array().into_iter().flatten() {
        println!("{}", defined(meaning));
    }
    for spec in reply["specs"].as_array().unwrap() {
        println!(
            "Checked {}  {}",
            spec["name"].as_str().unwrap(),
            spec["statement"].as_str().unwrap()
        );
        if let Some(names) = assumes(spec) {
            println!("  Assumes {names}");
        }
    }
}

// The postulates that a checked proof rests on, if there are any.
fn assumes(spec: &Value) -> Option<String> {
    let names = spec["postulates"].as_array().unwrap().iter();
    let names: Vec<_> = names.map(|name| name.as_str().unwrap()).collect();
    (!names.is_empty()).then(|| names.join(", "))
}

fn capital(word: &str) -> String {
    let (first, rest) = word.split_at(1);
    first.to_uppercase() + rest
}

// By which specs a function is defined, and what they leave open.
fn defined(meaning: &Value) -> String {
    let list = |key: &str| {
        let words = meaning[key].as_array().into_iter().flatten();
        words
            .filter_map(Value::as_str)
            .collect::<Vec<_>>()
            .join(", ")
    };
    let name = meaning["name"].as_str().unwrap_or_default();
    let waits = list("waits");
    if !waits.is_empty() {
        return format!("Not defined {name}: it waits for {waits}");
    }
    let (by, idle) = (list("by"), list("idle"));
    // Each gap on a line of its own, so that a forgotten one is seen.
    let lines = |key: &str, before: &str| {
        let gaps = meaning[key].as_array().into_iter().flatten();
        let gaps = gaps.filter_map(Value::as_str).collect::<Vec<_>>();
        gaps.join(&format!("\n  {before}"))
    };
    const PERHAPS: &str =
        "Too many conditions to tell in every case. Perhaps nothing is said about ";
    let gaps = lines("gaps", "Nothing is said about ");
    let unsure = lines("unsure", PERHAPS);
    let total = meaning["total"].as_str().unwrap_or_default().to_owned();
    if by.is_empty() {
        return format!("Nothing is said about {name}: the conditions of {idle} never hold");
    }
    let mut said = format!("Defined {name} by {by}");
    for (what, before, after) in [
        (idle, "The conditions of ", " never hold"),
        (list("valid"), "Its steps agree by ", ""),
        (list("postulates"), "Assumes ", ""),
        (total, "They leave nothing out by ", ""),
        (list("unfinished"), "Waits for ", ""),
        (gaps, "Nothing is said about ", ""),
        (unsure, PERHAPS, ""),
        (
            list("spare"),
            "Not needed: ",
            ". The checker sees that by itself",
        ),
    ] {
        if !what.is_empty() {
            said += &format!("\n  {before}{what}{after}");
        }
    }
    said
}
