use super::{
    Expr, Snapshot,
    parse::{Clause, Fact},
};

pub(super) fn snapshot(snapshot: &Snapshot, rendered: &str, compact: bool) -> Result<(), String> {
    let theorem = if snapshot.declarations.is_empty() {
        rendered
    } else {
        rendered
            .strip_prefix(&snapshot.declarations)
            .and_then(|suffix| suffix.strip_prefix('\n'))
            .ok_or("snapshot declarations changed")?
    };
    let mut raw = snapshot.facts.as_slice();
    for printed in super::parse::theorem(theorem)? {
        let offset = snapshot.facts.len() - raw.len() + 1;
        let count = match_fact(raw, printed, compact)
            .ok_or_else(|| format!("snapshot round trip changed assertion {offset}"))?;
        raw = &raw[count..];
    }
    if raw.is_empty() {
        Ok(())
    } else {
        Err("snapshot round trip dropped assertions".into())
    }
}

fn match_fact(raw: &[Expr], fact: Fact, compact: bool) -> Option<usize> {
    let current = raw.first()?;
    match fact {
        Fact::Clause(clause) if match_clause(current, &clause, compact) => Some(1),
        Fact::Rule(head, body) => {
            let Expr::Quant(quant) = current else {
                return None;
            };
            (quant.head == head && match_clause(&quant.body, &body, compact)).then_some(1)
        }
        Fact::Group {
            negative,
            guard,
            members,
        } if compact => {
            let shared = if negative {
                Expr::app("not", vec![guard])
            } else if guard.negative().is_none() {
                guard
            } else {
                return None;
            };
            let items = raw.get(..members.len())?;
            items
                .iter()
                .zip(&members)
                .all(|(a, member)| {
                    matches!(a.operands("or"), Some([x, y])
                    if (x == member && y == &shared) || (x == &shared && y == member))
                })
                .then_some(members.len())
        }
        _ => None,
    }
}

fn match_clause(raw: &Expr, printed: &Clause, compact: bool) -> bool {
    match printed {
        Clause::Plain(expression) => raw == expression,
        Clause::If(head, premises) if compact => {
            let Some(operands) = raw.operands("or") else {
                return false;
            };
            let mut unnegated = operands.iter().filter(|term| term.negative().is_none());
            unnegated.next() == Some(head)
                && unnegated.next().is_none()
                && operands
                    .iter()
                    .filter_map(Expr::negative)
                    .eq(premises.iter())
        }
        Clause::If(..) => false,
    }
}
