//! Generate ordinary, editable block arms. Replay has no automatic induction rule.
use super::parse;
use caffeine_kernel::syntax::{Applied, Constructor, Decl, DeclKind, ProofKind};
use std::collections::{BTreeMap, BTreeSet};

struct Datatype<'a> {
    constructors: &'a [Constructor],
    actuals: BTreeMap<&'a str, &'a str>,
}

impl<'a> Datatype<'a> {
    fn for_sort(decls: &'a [Decl], sort: &'a str) -> Option<Self> {
        let sort = Applied::parse(sort)?;
        let decl = decls.iter().find(|d| d.name == sort.head)?;
        let DeclKind::Data(constructors) = &decl.kind else {
            return None;
        };
        if decl.sort_params.len() != sort.args.len() {
            return None;
        }
        let actuals = decl
            .sort_params
            .iter()
            .map(String::as_str)
            .zip(sort.args)
            .collect();
        Some(Self {
            constructors,
            actuals,
        })
    }

    fn recursive_fields(&self, c: &Constructor, sort: &str) -> Result<usize, String> {
        c.fields.iter().try_fold(0, |count, field| {
            let recursive = if self.actuals.is_empty() {
                field == sort
            } else {
                Applied::substitute(field, &self.actuals).ok_or_else(|| {
                    format!("Cannot specialize field sort `{field}` for induction at `{sort}`")
                })? == sort
            };
            Ok(count + usize::from(recursive))
        })
    }
}

fn names(used: &mut BTreeSet<String>, prefix: &str, count: usize) -> Vec<String> {
    (1..)
        .map(|i| format!("{prefix}{i}"))
        .filter(|n| used.insert(n.clone()))
        .take(count)
        .collect()
}

fn arm(c: &Constructor, recursive: usize, indent: &str, used: &mut BTreeSet<String>) -> String {
    let fields = names(used, "field", c.fields.len());
    let ihs = names(used, "ih", recursive);
    let mut label = c.name.clone();
    if !fields.is_empty() {
        label.push_str(&format!("({})", fields.join(", ")));
    }
    if !ihs.is_empty() {
        label.push_str(&format!(" with {}", ihs.join(", ")));
    }
    format!("{indent}    {label} {{\n{indent}        close\n{indent}    }}\n")
}

pub fn scaffold(source: &str, selected: Option<&str>, variable: &str) -> Result<String, String> {
    let doc = parse(source)?;
    let mut targets = doc.authored().iter().filter(|d| {
        matches!(d.kind, DeclKind::Theorem { .. }) && selected.is_none_or(|s| d.name == s)
    });
    let (Some(d), None) = (targets.next(), targets.next()) else {
        return Err("Select one spec for induction".into());
    };
    let DeclKind::Theorem { params, proof, .. } = &d.kind else {
        unreachable!()
    };
    if !matches!(&proof.kind, ProofKind::Close { lines, .. } if lines.is_empty()) {
        return Err("Induction needs a direct goal without proof lines".into());
    }
    let mut choices = params
        .iter()
        .filter(|p| variable == "auto" || p.name == variable)
        .filter_map(|p| Datatype::for_sort(&doc.decls, &p.sort).map(|datatype| (p, datatype)));
    let (Some((param, datatype)), None) = (choices.next(), choices.next()) else {
        return Err("Induction needs one unambiguous datatype parameter. Use --induct NAME".into());
    };
    let slot = doc
        .slots
        .iter()
        .find(|s| s.theorem == d.name && s.check.is_none())
        .ok_or("Missing direct proof slot")?;
    let mut used = source
        .split(|c: char| !c.is_alphanumeric() && c != '_' && c != '!')
        .map(String::from)
        .collect();
    let indent = &slot.indent;
    let mut text = format!("\n{indent}induction {} {{\n", param.name);
    for c in datatype.constructors {
        let recursive = datatype.recursive_fields(c, &param.sort)?;
        text.push_str(&arm(c, recursive, indent, &mut used));
    }
    text.push_str(&format!("{indent}}}\n"));
    let mut out = source.to_owned();
    out.replace_range(slot.insert..slot.body_end, &text);
    parse(&out)?;
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::scaffold;

    #[test]
    fn specialized_induction_keeps_bare_arms_and_counts_recursive_fields() {
        let source = "data List[A] = Nil | Cons(A, List[A])
spec sample[ih1](xs: List[List[ih1]]) { xs = xs }
proof sample {
    close
}
";
        let generated = scaffold(source, Some("sample"), "auto").unwrap();
        assert!(generated.contains("induction xs {"));
        assert!(generated.contains("Nil {"));
        assert!(generated.contains("Cons(field1, field2) with ih2 {"));
        assert!(!generated.contains("ih3"));
    }

    #[test]
    fn automatic_induction_keeps_ambiguity_and_unsaturated_sort_checks() {
        let source = "data List[A] = Nil | Cons(A, List[A])
spec sample(xs: List[Int], ys: List[Bool]) { true }
proof sample {
    close
}
";
        assert!(scaffold(source, Some("sample"), "auto").is_err());
        assert!(
            scaffold(source, Some("sample"), "ys")
                .unwrap()
                .contains("induction ys {")
        );
        let source = source.replace("List[Int]", "List");
        assert!(scaffold(&source, Some("sample"), "xs").is_err());
    }
}
