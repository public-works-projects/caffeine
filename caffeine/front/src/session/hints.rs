//! Advisory matches only. No event text is interpolated as a source edit.
use caffeine_discovery::SExpr;
use caffeine_front::v1::{self, Document, Slot};
use caffeine_kernel::{
    Obligation, close_cases,
    syntax::{DeclKind, ProofKind, Use},
};
use std::collections::{BTreeMap, BTreeSet};

fn symbol<'a>(node: &SExpr<'a>) -> Option<&'a str> {
    let atom = node.atom()?;
    Some(
        atom.strip_prefix('|')
            .and_then(|s| s.strip_suffix('|'))
            .unwrap_or(atom),
    )
}

pub type Order = BTreeMap<String, Vec<String>>;

// NNF creates declarations in reverse order. Join on both qid and binder
// and ignore partial or ambiguous records, leaving the actual trace intact.
fn ordered<'a>(
    events: &'a [String],
    prefix: &str,
    order: &Order,
) -> Vec<(&'a str, Vec<SExpr<'a>>)> {
    let mut ambiguous = BTreeSet::new();
    let mut groups = BTreeMap::<&str, BTreeMap<&str, SExpr>>::new();
    for raw in events
        .iter()
        .filter_map(|e| e.strip_prefix(prefix))
        .take(96)
    {
        let Ok(SExpr::List(mut args)) = SExpr::parse(raw) else {
            continue;
        };
        let [head, binder, _] = args.as_slice() else {
            continue;
        };
        if let (Some(n), Some(b)) = (symbol(head), symbol(binder))
            && order.contains_key(n)
        {
            let records = groups.entry(n).or_default();
            let term = args.pop().unwrap();
            if records.get(b).is_some_and(|prior| prior != &term) {
                ambiguous.insert(n);
            }
            records.insert(b, term);
        }
    }
    groups
        .into_iter()
        .filter_map(|(n, mut bindings)| {
            if ambiguous.contains(n) {
                return None;
            }
            let terms = order[n]
                .iter()
                .map(|b| bindings.remove(b.as_str()))
                .collect::<Option<Vec<_>>>()?;
            (!terms.is_empty() && bindings.is_empty()).then_some((n, terms))
        })
        .collect()
}

struct Candidates<'a> {
    goal: &'a Obligation,
    witnesses: BTreeMap<String, String>,
    lines: Vec<String>,
}

impl Candidates<'_> {
    fn term(&self, node: &SExpr<'_>) -> Option<String> {
        if let Some(n) = symbol(node) {
            if n.bytes().all(|c| c.is_ascii_digit())
                && self.goal.signatures.contains_key(&format!("$int.{n}"))
            {
                return Some(n.into());
            }
            if let Some(w) = self.witnesses.get(n) {
                return Some(w.clone());
            }
            if self.goal.locals.contains_key(n)
                || self
                    .goal
                    .signatures
                    .get(n)
                    .is_some_and(|(args, _)| args.is_empty())
            {
                return Some(n.into());
            }
            return None;
        }
        let (head, args) = node.list()?.split_first()?;
        let name = symbol(head)?;
        if name == "-"
            && args.len() == 1
            && let Some(n) = symbol(&args[0])
            && n.bytes().all(|b| b.is_ascii_digit())
            && self.goal.signatures.contains_key(&format!("$int.-{n}"))
        {
            return Some(format!("-{n}"));
        }
        let (domain, _) = self.goal.signatures.get(name)?;
        if args.len() != domain.len() || name.starts_with('$') {
            return None;
        }
        Some(format!("{name}({})", self.arguments(args)?))
    }

    fn arguments(&self, args: &[SExpr<'_>]) -> Option<String> {
        Some(
            args.iter()
                .map(|a| self.term(a))
                .collect::<Option<Vec<_>>>()?
                .join(", "),
        )
    }

    fn instance(&self, event: &str, payload: &SExpr<'_>) -> Option<String> {
        let (name, args) = payload.list()?.split_first()?;
        let n = symbol(name)?;
        if !self.goal.hypotheses.contains_key(n) && !self.goal.globals.contains_key(n) {
            return None;
        }
        let args = match (event, args) {
            ("requested", [_, ..]) => self.arguments(args)?,
            _ => return None,
        };
        Some(format!("use {n}({args})"))
    }

    fn link(&mut self, events: &[String], uses: &[Use], order: &Order) {
        let mut taken = self.goal.reserved.clone();
        taken.extend(uses.iter().flat_map(|u| u.witnesses.iter().cloned()));
        for (n, terms) in ordered(events, "skolem ", order) {
            if !self.goal.hypotheses.contains_key(n)
                || terms.iter().any(|term| symbol(term).is_none())
            {
                continue;
            }
            let existing = uses
                .iter()
                .find(|u| u.name == n && u.args.is_empty() && !u.witnesses.is_empty());
            let mut names = Vec::new();
            for term in terms {
                let name = existing
                    .and_then(|u| u.witnesses.get(names.len()))
                    .cloned()
                    .unwrap_or_else(|| fresh_witness(&mut taken));
                self.witnesses
                    .insert(symbol(&term).unwrap().into(), name.clone());
                names.push(name);
            }
            if existing.is_none() {
                self.lines
                    .push(format!("use {n} with {}", names.join(", ")));
            }
        }
        for (n, terms) in ordered(events, "der ", order) {
            if self.lines.len() >= 96 {
                break;
            }
            if let Some(args) = self.arguments(&terms) {
                self.lines.push(format!("use {n}({args})"));
            }
        }
    }
}

fn fresh_witness(taken: &mut BTreeSet<String>) -> String {
    for i in 0.. {
        let name = if i < 26 {
            format!("x{}", char::from(b'a' + i as u8))
        } else {
            format!("w{i}")
        };
        if taken.insert(name.clone()) {
            return name;
        }
    }
    unreachable!()
}

fn existing<'a>(doc: &'a Document, goal: &Obligation) -> Option<&'a [Use]> {
    let d = doc.decls.iter().find(|d| d.name == goal.theorem)?;
    let DeclKind::Theorem { proof, .. } = &d.kind else {
        return None;
    };
    let proof = if let ProofKind::Induction { cases, .. } = &proof.kind {
        &cases
            .iter()
            .find(|c| Some(&c.constructor) == goal.case.as_ref())?
            .proof
    } else {
        proof
    };
    if let ProofKind::Close { uses, .. } = &proof.kind {
        Some(uses)
    } else {
        None
    }
}

fn replay(source: &str, slot: &Slot, lines: &[String]) -> Option<bool> {
    let text = v1::insert(source, slot, lines);
    let doc = v1::parse(&text).ok()?;
    let cases = close_cases(&doc.decls, &slot.theorem).ok()?;
    let case = cases.iter().find(|c| c.goal.case == slot.case)?;
    Some(case.open.is_none())
}

#[derive(Debug, PartialEq)]
pub struct Proposal {
    pub lines: Vec<String>,
    pub aliases: Vec<String>,
}

// Local heuristic. Try the empty edit first, then the observed bindings.
// Remove instantiations before their binders. Reparse each trial, so a use
// referencing a deleted witness cannot validate the remaining proposal.
pub fn propose(
    source: &str,
    doc: &Document,
    slot: &Slot,
    goal: &Obligation,
    events: &[String],
    order: &Order,
) -> Option<Proposal> {
    if replay(source, slot, &[]) == Some(true) {
        return Some(Proposal {
            lines: vec![],
            aliases: vec![],
        });
    }
    let mut hints = Candidates {
        goal,
        witnesses: BTreeMap::new(),
        lines: vec![],
    };
    let uses = existing(doc, goal)?;
    hints.link(events, uses, order);
    for event in events {
        if hints.lines.len() >= 96 {
            break;
        }
        if let Some((kind, data)) = event.split_once(' ')
            && kind == "requested"
            && let Ok(payload) = SExpr::parse(data)
            && let Some(line) = hints.instance(kind, &payload)
            && !hints.lines.contains(&line)
        {
            hints.lines.push(line);
            if hints.lines.len() >= 96 {
                break;
            }
        }
    }
    let lines = minimize(source, slot, hints.lines)?;
    // Match witnesses against the retained edit, not the full candidate set.
    let edited = v1::parse(&v1::insert(source, slot, &lines)).ok()?;
    let retained = existing(&edited, goal)?;
    let aliases = hints
        .witnesses
        .into_iter()
        .filter_map(|(solver, proof)| {
            let index = retained.iter().position(|u| u.witnesses.contains(&proof))?;
            let role = if index < uses.len() {
                "source witness"
            } else {
                "proposed witness"
            };
            Some(format!("{solver} ↦ {proof} · {role}"))
        })
        .collect();
    Some(Proposal { lines, aliases })
}

fn minimize(source: &str, slot: &Slot, mut lines: Vec<String>) -> Option<Vec<String>> {
    if replay(source, slot, &lines) != Some(true) {
        let mut possible = vec![];
        for line in lines {
            possible.push(line);
            match replay(source, slot, &possible) {
                Some(true) => break,
                None => {
                    possible.pop();
                }
                Some(false) => {}
            }
        }
        if replay(source, slot, &possible) != Some(true) {
            return None;
        }
        lines = possible;
    }
    for i in (0..lines.len()).rev() {
        let removed = lines.remove(i);
        if replay(source, slot, &lines) != Some(true) {
            lines.insert(i, removed);
        }
    }
    Some(lines)
}
