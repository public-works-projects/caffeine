#![forbid(unsafe_code)]

mod search;
use caffeine_discovery::Stage;
use caffeine_kernel::{Report, syntax::Error};
use std::{
    env, fs,
    io::{self, Read},
    process::ExitCode,
};

const HELP: &str = "Caffeine • discovery and independent proof checking

  caffeine check [--independent] FILE [THEOREM]
  caffeine prove FILE [THEOREM] [--induct NAME|auto] [--rlimit N]
  caffeine inspect FILE [THEOREM] [--stage STAGE [--induct NAME|auto] [--rlimit N]]
  caffeine explain-trust FILE THEOREM

Use - to read source from stdin. A selection checks the prefix through
THEOREM after parsing the whole file. All checks run without Z3.
Stages: core, query, smt, preprocessing, search, reconstruction, proof, all.
Discovery writes source to stdout and never edits your files.";

fn diagnostic(path: &str, source: &str, err: Error) -> String {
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

fn names(values: &[String]) -> String {
    if values.is_empty() {
        "none".to_owned()
    } else {
        values.join(", ")
    }
}

fn display(action: &str, report: Report) {
    println!("checked {}  [independent]", report.name);
    println!("  {}", report.statement);
    if action == "inspect" {
        for step in report.obligations {
            println!("  {step}");
        }
    }
    println!("  direct premises: {}", names(&report.direct));
    println!("  axioms (transitive): {}", names(&report.axioms));
    if action == "explain-trust" {
        for line in report.dependencies {
            println!("    {line}");
        }
        println!("  solver dependencies: none");
    }
}

fn main() -> ExitCode {
    let Ok(args) = env::args_os()
        .skip(1)
        .map(|s| s.into_string())
        .collect::<Result<Vec<_>, _>>()
    else {
        eprintln!("expected UTF-8 paths and arguments");
        return ExitCode::from(2);
    };
    let Some((action, rest)) = args.split_first() else {
        eprintln!("{HELP}");
        return ExitCode::from(2);
    };
    let usage = || {
        eprintln!("invalid arguments\n\n{HELP}");
        ExitCode::from(2)
    };
    let rest = match action.as_str() {
        "-h" | "--help" => {
            println!("{HELP}");
            return ExitCode::SUCCESS;
        }
        "-V" | "--version" => {
            println!("caffeine {}", env!("CARGO_PKG_VERSION"));
            return ExitCode::SUCCESS;
        }
        "check" if rest.first().is_some_and(|s| s == "--independent") => &rest[1..],
        "check" | "inspect" | "prove" | "explain-trust" => rest,
        _ => return usage(),
    };
    let mut positional = vec![];
    let mut stage = None;
    let mut limit = None;
    let mut induct = None;
    let mut args = rest.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match arg {
            "--stage" if action == "inspect" && stage.is_none() => {
                stage = Some(match args.next() {
                    Some("core") => Stage::Core,
                    Some("query") => Stage::Query,
                    Some("smt") => Stage::Smt,
                    Some("preprocessing") => Stage::Preprocessing,
                    Some("search") => Stage::Search,
                    Some("reconstruction") => Stage::Reconstruction,
                    Some("proof") => Stage::Proof,
                    Some("all") => Stage::All,
                    _ => return usage(),
                })
            }
            "--induct" if induct.is_none() => {
                let Some(var) = args.next() else {
                    return usage();
                };
                induct = Some(var);
            }
            "--rlimit" if limit.is_none() => {
                let Some(n) = args
                    .next()
                    .and_then(|n| n.parse::<u32>().ok())
                    .filter(|&n| n > 0)
                else {
                    return usage();
                };
                limit = Some(n);
            }
            option if option.starts_with("--") => return usage(),
            value => positional.push(value),
        }
    }
    if action == "prove" {
        stage = Some(Stage::Proof);
    }
    if stage.is_none() && (limit.is_some() || induct.is_some()) {
        return usage();
    }
    let (path, selected) = match positional.as_slice() {
        [path] if action != "explain-trust" => (*path, None),
        [path, theorem] => (*path, Some(*theorem)),
        _ => return usage(),
    };
    if path.starts_with("--") {
        return usage();
    }
    let input = if path == "-" {
        let mut buf = String::new();
        io::stdin().read_to_string(&mut buf).map(|_| buf)
    } else {
        fs::read_to_string(path)
    };
    let source = match input {
        Ok(text) => text,
        Err(err) => {
            eprintln!("{path}: {err}");
            return ExitCode::from(2);
        }
    };
    if let Some(stage) = stage {
        let options = search::Options {
            stage,
            limit: limit.unwrap_or(1_000_000),
            induct,
        };
        return match search::run(path, &source, selected, options) {
            Ok(text) => {
                print!("{text}");
                ExitCode::SUCCESS
            }
            Err(message) => {
                eprintln!("{message}");
                ExitCode::FAILURE
            }
        };
    }
    match caffeine_front::parse(&source).and_then(|decls| caffeine_kernel::check(&decls, selected))
    {
        Ok(reports) => {
            for report in reports {
                display(action, report);
            }
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("{}", diagnostic(path, &source, err));
            ExitCode::FAILURE
        }
    }
}
