use crate::session::Stage;

pub struct Options<'a> {
    pub stage: Stage,
    pub limit: u32,
    pub induct: Option<&'a str>,
}

pub const HELP: &str = "Caffeine • discovery and independent proof checking

  caffeine studio [FILE]
  caffeine check [--independent] FILE [THEOREM]
  caffeine prove FILE [THEOREM] [--induct NAME|auto] [--rlimit N]
  caffeine inspect FILE [THEOREM] [--stage STAGE [--induct NAME|auto] [--rlimit N]]
  caffeine explain-trust FILE THEOREM

Use - to read source from stdin. A selection checks the prefix through
THEOREM after parsing the whole file. All checks run without Z3.
Stages: core, query, smt, preprocessing, search, reconstruction, proof, all, json.
Discovery writes source to stdout and never edits your files.";

pub enum Invocation<'a> {
    Help,
    Version,
    Studio(Option<&'a str>),
    Run(Command<'a>),
}

pub struct Command<'a> {
    pub path: &'a str,
    pub selected: Option<&'a str>,
    pub mode: Mode<'a>,
}

pub enum Mode<'a> {
    Replay(ReplayOutput),
    Search(Options<'a>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ReplayOutput {
    Check,
    Inspect,
    Trust,
}

pub fn parse(args: &[String]) -> Option<Invocation<'_>> {
    let (action, rest) = args.split_first()?;
    let rest = match action.as_str() {
        "-h" | "--help" => return Some(Invocation::Help),
        "-V" | "--version" => return Some(Invocation::Version),
        "studio" if rest.len() <= 1 => {
            return Some(Invocation::Studio(rest.first().map(String::as_str)));
        }
        "check" if rest.first().is_some_and(|s| s == "--independent") => &rest[1..],
        "check" | "inspect" | "prove" | "explain-trust" => rest,
        _ => return None,
    };
    let flags = Arguments::parse(rest, action == "inspect")?;
    let (path, selected) = match flags.positional.as_slice() {
        [path] if action != "explain-trust" => (*path, None),
        [path, theorem] => (*path, Some(*theorem)),
        _ => return None,
    };
    Some(Invocation::Run(Command {
        path,
        selected,
        mode: flags.mode(action)?,
    }))
}

#[derive(Default)]
struct Arguments<'a> {
    positional: Vec<&'a str>,
    stage: Option<Stage>,
    induct: Option<&'a str>,
    limit: Option<u32>,
}

impl<'a> Arguments<'a> {
    fn parse(rest: &'a [String], allow_stage: bool) -> Option<Self> {
        let mut options = Self::default();
        let mut args = rest.iter().map(String::as_str);
        while let Some(arg) = args.next() {
            match arg {
                "--stage" if allow_stage && options.stage.is_none() => {
                    options.stage = Some(stage(args.next()?)?);
                }
                "--induct" if options.induct.is_none() => {
                    options.induct = Some(args.next()?);
                }
                "--rlimit" if options.limit.is_none() => {
                    options.limit = Some(args.next()?.parse::<u32>().ok().filter(|&n| n > 0)?);
                }
                option if option.starts_with("--") => return None,
                value => options.positional.push(value),
            }
        }
        Some(options)
    }

    fn mode(&self, action: &str) -> Option<Mode<'a>> {
        let stage = if action == "prove" {
            Some(Stage::Proof)
        } else {
            self.stage
        };
        if let Some(stage) = stage {
            return Some(Mode::Search(Options {
                stage,
                limit: self.limit.unwrap_or(1_000_000),
                induct: self.induct,
            }));
        }
        if self.induct.is_some() || self.limit.is_some() {
            return None;
        }
        Some(Mode::Replay(match action {
            "check" => ReplayOutput::Check,
            "inspect" => ReplayOutput::Inspect,
            "explain-trust" => ReplayOutput::Trust,
            _ => return None,
        }))
    }
}

fn stage(name: &str) -> Option<Stage> {
    Some(match name {
        "core" => Stage::Core,
        "query" => Stage::Query,
        "smt" => Stage::Smt,
        "preprocessing" => Stage::Preprocessing,
        "search" => Stage::Search,
        "reconstruction" => Stage::Reconstruction,
        "proof" => Stage::Proof,
        "all" => Stage::All,
        "json" => Stage::Json,
        _ => return None,
    })
}
