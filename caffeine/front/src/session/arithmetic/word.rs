//! FW-EVAL. Only propose exact source terms. The kernel checks the
//! calculation or additive inverse before this edit can be offered.
use super::{Obligation, Proof, source};
use caffeine_kernel::syntax::{Expr, word};

pub(super) fn application(
    head: &str,
    texts: &[String],
    sorts: &[String],
) -> Option<(String, String)> {
    if let Some((width, value)) = word::literal(head) {
        return texts
            .is_empty()
            .then(|| (format!("word({width}, {value})"), format!("Word[{width}]")));
    }
    let [a, b] = texts else { return None };
    let [left, right] = sorts else { return None };
    if left != right || word::width(left).is_none() {
        return None;
    }
    let output = if matches!(head, "$word.add" | "$word.sub") {
        left.clone()
    } else {
        "Bool".into()
    };
    Some((format!("{}({a}, {b})", word::operator(head)?), output))
}

pub(super) fn propose(goal: &Obligation, label: &str) -> Option<Proof> {
    let (atom, prefix) = match &goal.goal {
        Expr::Imp(atom, bottom) if **bottom == Expr::False => (atom.as_ref(), "not "),
        other => (other, ""),
    };
    match atom {
        Expr::App(head, _) if word::operator(head).is_some() => (),
        Expr::Eq(left, _) if word::width(&source::sort(goal, left)?).is_some() => (),
        _ => return None,
    }
    let term = source::rendered(goal, atom)?;
    Some(vec![format!("arith {label}: {prefix}{term} by word")])
}
