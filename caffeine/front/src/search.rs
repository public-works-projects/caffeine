use caffeine_discovery::{Stage, attempt};
use caffeine_front::{fill, parse, scaffold};
use caffeine_kernel::{
    check, obligations,
    syntax::{DeclKind, Hint, Proof, ProofKind},
};

pub struct Options<'a> {
    pub stage: Stage,
    pub limit: u32,
    pub induct: Option<&'a str>,
}

fn slot<'a>(proof: &'a Proof, case: Option<&str>) -> &'a [Hint] {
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

pub fn run(
    path: &str,
    input: &str,
    selected: Option<&str>,
    options: Options<'_>,
) -> Result<String, String> {
    let mut source = input.to_string();
    let mut decls = parse(input).map_err(|e| super::diagnostic(path, input, e))?;
    let mut names = vec![];
    for d in &decls {
        if matches!(d.kind, DeclKind::Theorem { .. }) {
            names.push(d.name.clone());
        }
        if selected == Some(&d.name) {
            break;
        }
    }
    if names.is_empty() || selected.is_some_and(|n| names.last().is_none_or(|s| s != n)) {
        return Err(format!("no matching theorem in {path}"));
    }
    if options.induct.is_some() && selected.is_none() && names.len() != 1 {
        return Err("select one theorem for --induct".into());
    }
    let mut report = String::new();
    let total = names.len();
    for (index, name) in names.into_iter().enumerate() {
        let wanted = selected.is_none_or(|s| s == name);
        let last = index + 1 == total;
        let inspect_only =
            wanted && (options.stage.offline() || (options.stage.diagnostic() && last));
        if let Some(var) = options.induct.filter(|_| wanted) {
            let var = if var == "auto" {
                let d = decls.iter().find(|d| d.name == name).unwrap();
                let DeclKind::Theorem { params, .. } = &d.kind else {
                    return Err("expected a theorem".into());
                };
                let vars: Vec<_> = params
                    .iter()
                    .filter(|p| {
                        decls
                            .iter()
                            .any(|d| d.name == p.sort && matches!(d.kind, DeclKind::Data(_)))
                    })
                    .collect();
                if vars.len() != 1 {
                    return Err("automatic induction needs one unambiguous datatype parameter. Use --induct NAME".into());
                }
                &vars[0].name
            } else {
                var
            };
            source = scaffold(&source, &decls, &name, var)
                .map_err(|e| super::diagnostic(path, &source, e))?;
            decls = parse(&source).map_err(|e| super::diagnostic(path, &source, e))?;
        }
        let target = decls.iter().find(|d| d.name == name).unwrap();
        let DeclKind::Theorem { proof, .. } = &target.kind else {
            return Err(format!("'{name}' is not a theorem"));
        };
        if !wanted && unresolved(proof) && options.stage.offline() {
            return Err(format!(
                "earlier theorem '{name}' still contains auto. Prove it first to inspect this prefix without search."
            ));
        }
        let goals = obligations(&decls, &name).map_err(|e| super::diagnostic(path, &source, e))?;
        let mut edits = vec![];
        for goal in goals {
            let case = goal.case.clone();
            let is_hole = goal.auto;
            if !is_hole
                && !(wanted
                    && (options.stage.offline()
                        || options.stage.diagnostic()
                        || options.stage == Stage::All))
            {
                continue;
            }
            let hints = slot(proof, case.as_deref());
            let stage = if wanted { options.stage } else { Stage::Proof };
            let attempt = attempt(goal, hints, stage, options.limit, is_hole && !inspect_only)?;
            if wanted && options.stage != Stage::Proof {
                if options.stage == Stage::Smt && !report.is_empty() {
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
                let formatted = proof.replace('\n', &format!("\n{indent}"));
                edits.push((case, formatted));
            }
        }
        if inspect_only {
            if !last && unresolved(proof) {
                report.push_str("\n; Later queries pending. This theorem must be checked before it can become a premise.\n");
                break;
            }
            continue;
        }
        if !edits.is_empty() {
            source = fill(&source, &decls, &name, &edits)
                .map_err(|e| super::diagnostic(path, &source, e))?;
            decls = parse(&source).map_err(|e| super::diagnostic(path, &source, e))?;
        }
        check(&decls, Some(&name)).map_err(|e| super::diagnostic(path, &source, e))?;
        if wanted && matches!(options.stage, Stage::Reconstruction | Stage::All) {
            report.push_str(&format!("checked {name}  [independent]\n"));
        }
    }
    if matches!(
        options.stage,
        Stage::Proof | Stage::Reconstruction | Stage::All
    ) && selected.is_none()
    {
        check(&decls, None).map_err(|e| super::diagnostic(path, &source, e))?;
    }
    if options.stage == Stage::All {
        report.push_str("\n[proof]\n");
        report.push_str(&source);
    }
    Ok(if options.stage == Stage::Proof {
        source
    } else {
        report
    })
}
