use caffeine_discovery::{Stage, attempt};
use caffeine_front::{fill, parse, scaffold};
use caffeine_kernel::{
    Obligation, check, obligations,
    syntax::{Decl, DeclKind, Error, Hint, Proof, ProofKind},
};
use std::ops::ControlFlow;

pub struct Options<'a> {
    pub stage: Stage,
    pub limit: u32,
    pub induct: Option<&'a str>,
}

struct Document<'a> {
    path: &'a str,
    source: String,
    declarations: Vec<Decl>,
}

impl<'a> Document<'a> {
    fn parse(path: &'a str, source: String) -> Result<Self, String> {
        let declarations = parse(&source).map_err(|e| super::diagnostic(path, &source, e))?;
        Ok(Self {
            path,
            source,
            declarations,
        })
    }

    fn diagnose(&self, error: Error) -> String {
        super::diagnostic(self.path, &self.source, error)
    }

    fn replace_source(&mut self, source: String) -> Result<(), String> {
        *self = Self::parse(self.path, source)?;
        Ok(())
    }

    fn replay(&self, selected: Option<&str>) -> Result<(), String> {
        check(&self.declarations, selected)
            .map(|_| ())
            .map_err(|e| self.diagnose(e))
    }
}

pub fn run(
    path: &str,
    input: &str,
    selected: Option<&str>,
    options: Options<'_>,
) -> Result<String, String> {
    let mut document = Document::parse(path, input.to_string())?;
    let names = theorem_names(&document, selected)?;
    if options.induct.is_some() && selected.is_none() && names.len() != 1 {
        return Err("select one theorem for --induct".into());
    }
    let mut report = String::new();
    for (index, name) in names.iter().enumerate() {
        let wanted = selected.is_none_or(|s| s == name);
        let last = index + 1 == names.len();
        if process_theorem(&mut document, name, wanted, last, &options, &mut report)?.is_break() {
            break;
        }
    }
    if matches!(
        options.stage,
        Stage::Proof | Stage::Reconstruction | Stage::All
    ) && selected.is_none()
    {
        document.replay(None)?;
    }
    if options.stage == Stage::All {
        report.push_str("\n[proof]\n");
        report.push_str(&document.source);
    }
    Ok(if options.stage == Stage::Proof {
        document.source
    } else {
        report
    })
}

fn theorem_names(document: &Document<'_>, selected: Option<&str>) -> Result<Vec<String>, String> {
    let mut names = Vec::new();
    for d in &document.declarations {
        if matches!(d.kind, DeclKind::Theorem { .. }) {
            names.push(d.name.clone());
        }
        if selected == Some(&d.name) {
            break;
        }
    }
    if names.is_empty() || selected.is_some_and(|n| names.last().is_none_or(|s| s != n)) {
        return Err(format!("no matching theorem in {}", document.path));
    }
    Ok(names)
}

fn process_theorem(
    document: &mut Document<'_>,
    name: &str,
    wanted: bool,
    last: bool,
    options: &Options<'_>,
    report: &mut String,
) -> Result<ControlFlow<()>, String> {
    if let Some(var) = options.induct.filter(|_| wanted) {
        add_induction(document, name, var)?;
    }
    let target = document
        .declarations
        .iter()
        .find(|d| d.name == name)
        .expect("theorem name from this document");
    let DeclKind::Theorem { proof, .. } = &target.kind else {
        return Err(format!("'{name}' is not a theorem"));
    };
    if !wanted && unresolved(proof) && options.stage.offline() {
        return Err(format!(
            "earlier theorem '{name}' still contains auto. Prove it first to inspect this prefix without search."
        ));
    }
    let goals = obligations(&document.declarations, name).map_err(|e| document.diagnose(e))?;
    let stage = if wanted { options.stage } else { Stage::Proof };
    let inspect_only = stage.offline() || (stage.diagnostic() && last);
    let edits = attempt_goals(goals, proof, stage, options.limit, inspect_only, report)?;
    if inspect_only {
        return Ok(inspect_progress(last, proof, report));
    }
    apply_edits(document, name, &edits)?;
    document.replay(Some(name))?;
    if wanted && matches!(stage, Stage::Reconstruction | Stage::All) {
        report.push_str(&format!("checked {name}  [independent]\n"));
    }
    Ok(ControlFlow::Continue(()))
}

fn inspect_progress(last: bool, proof: &Proof, report: &mut String) -> ControlFlow<()> {
    if !last && unresolved(proof) {
        report.push_str(
            "\n; Later queries pending. This theorem must be checked before it can become a premise.\n",
        );
        ControlFlow::Break(())
    } else {
        ControlFlow::Continue(())
    }
}

fn add_induction(document: &mut Document<'_>, name: &str, var: &str) -> Result<(), String> {
    let var = if var == "auto" {
        induction_parameter(&document.declarations, name)?
    } else {
        var
    };
    let source = scaffold(&document.source, &document.declarations, name, var)
        .map_err(|e| document.diagnose(e))?;
    document.replace_source(source)
}

fn induction_parameter<'a>(declarations: &'a [Decl], name: &str) -> Result<&'a str, String> {
    let target = declarations
        .iter()
        .find(|d| d.name == name)
        .expect("theorem name from this document");
    let DeclKind::Theorem { params, .. } = &target.kind else {
        return Err("expected a theorem".into());
    };
    let mut vars = params.iter().filter(|p| {
        declarations
            .iter()
            .any(|d| d.name == p.sort && matches!(d.kind, DeclKind::Data(_)))
    });
    if let (Some(var), None) = (vars.next(), vars.next()) {
        Ok(&var.name)
    } else {
        Err(
            "automatic induction needs one unambiguous datatype parameter. Use --induct NAME"
                .into(),
        )
    }
}

type ProofEdit = (Option<String>, String);

fn attempt_goals(
    goals: Vec<Obligation>,
    proof: &Proof,
    stage: Stage,
    limit: u32,
    inspect_only: bool,
    report: &mut String,
) -> Result<Vec<ProofEdit>, String> {
    let mut edits = Vec::new();
    for goal in goals {
        if !goal.auto && !(stage.offline() || stage.diagnostic() || stage == Stage::All) {
            continue;
        }
        let case = goal.case.clone();
        let need_proof = goal.auto && !inspect_only;
        let attempt = attempt(
            goal,
            hints(proof, case.as_deref()),
            stage,
            limit,
            need_proof,
        )?;
        if stage != Stage::Proof {
            if stage == Stage::Smt && !report.is_empty() {
                report.push_str("(reset)\n");
            }
            report.push_str(attempt.text.trim_end());
            report.push('\n');
        }
        if let Some(proof) = attempt.proof {
            let indent = if case.is_some() {
                "            "
            } else {
                "    "
            };
            edits.push((case, proof.replace('\n', &format!("\n{indent}"))));
        }
    }
    Ok(edits)
}

fn apply_edits(document: &mut Document<'_>, name: &str, edits: &[ProofEdit]) -> Result<(), String> {
    if !edits.is_empty() {
        let source = fill(&document.source, &document.declarations, name, edits)
            .map_err(|e| document.diagnose(e))?;
        document.replace_source(source)?;
    }
    Ok(())
}

fn hints<'a>(proof: &'a Proof, case: Option<&str>) -> &'a [Hint] {
    let proof = match (&proof.kind, case) {
        (ProofKind::Induction { cases, .. }, Some(name)) => {
            &cases
                .iter()
                .find(|c| c.constructor == name)
                .expect("case from this declaration")
                .proof
        }
        _ => proof,
    };
    match &proof.kind {
        ProofKind::Auto { hints, .. } => hints,
        _ => &[],
    }
}

fn unresolved(proof: &Proof) -> bool {
    match &proof.kind {
        ProofKind::Auto { .. } => true,
        ProofKind::Induction { cases, .. } => cases.iter().any(|c| unresolved(&c.proof)),
        _ => false,
    }
}
