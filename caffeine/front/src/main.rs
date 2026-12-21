#![forbid(unsafe_code)]

mod cli;
mod session;
mod studio;

use caffeine_kernel::{Report, syntax::Error};
use cli::{Command, HELP, Invocation, Mode, ReplayOutput};
use std::{
    env, fs,
    io::{self, Read},
    process::ExitCode,
};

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

fn display(output: ReplayOutput, report: Report) {
    println!("checked {}  [independent]", report.name);
    println!("  {}", report.statement);
    if output == ReplayOutput::Inspect {
        for step in report.obligations {
            println!("  {step}");
        }
    }
    println!("  direct premises: {}", names(&report.direct));
    println!("  axioms (transitive): {}", names(&report.axioms));
    if output == ReplayOutput::Trust {
        for line in report.dependencies {
            println!("    {line}");
        }
        println!("  solver dependencies: none");
    }
}

fn read_source(path: &str) -> io::Result<String> {
    if path == "-" {
        let mut buf = String::new();
        io::stdin().read_to_string(&mut buf)?;
        Ok(buf)
    } else {
        fs::read_to_string(path)
    }
}

fn run(command: Command<'_>) -> Result<(), (ExitCode, String)> {
    let Command {
        path,
        selected,
        mode,
    } = command;
    let source = read_source(path).map_err(|err| (ExitCode::from(2), format!("{path}: {err}")))?;
    match mode {
        Mode::Search(options) => {
            let text = session::search(&source, selected, options)
                .map_err(|message| (ExitCode::FAILURE, message))?;
            print!("{text}");
        }
        Mode::Replay(output) => {
            let reports = caffeine_front::parser::parse(&source)
                .and_then(|doc| caffeine_kernel::check(&doc.decls, selected))
                .map_err(|err| (ExitCode::FAILURE, diagnostic(path, &source, err)))?;
            for report in reports {
                display(output, report);
            }
        }
    }
    Ok(())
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
    match cli::parse(&args) {
        Some(Invocation::Help) => println!("{HELP}"),
        Some(Invocation::Version) => println!("caffeine {}", env!("CARGO_PKG_VERSION")),
        Some(Invocation::Studio(path)) => {
            let source = path.map(read_source).transpose().map_err(|e| e.to_string());
            if let Err(e) = source.and_then(|s| studio::serve(&s.unwrap_or_default())) {
                eprintln!("{e}");
                return ExitCode::FAILURE;
            }
        }
        Some(Invocation::Run(command)) => {
            if let Err((status, message)) = run(command) {
                eprintln!("{message}");
                return status;
            }
        }
        None => {
            if args.is_empty() {
                eprintln!("{HELP}");
            } else {
                eprintln!("invalid arguments\n\n{HELP}");
            }
            return ExitCode::from(2);
        }
    }
    ExitCode::SUCCESS
}
