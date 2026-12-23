//! R-ORDER-01. [Gentzen1935I] Universal and implication elimination.
//! Only the canonical bundle checked in isolation enables these instances.
//! No rule here decides integer order or creates an arithmetic proof row.
use super::{Kind, Term};
use crate::{Names, Theory, syntax::ordering::laws::LINKS};

impl Theory {
    fn link(&self, name: &str, call: &Term) -> Option<Term> {
        if !self.ordering {
            return None;
        }
        let Kind::App(head, args) = call.kind() else {
            return None;
        };
        let [a, b] = args.as_slice() else { return None };
        if head != "compare" || call.sort() != "Ordering" || a.sort() != "Int" || b.sort() != "Int"
        {
            return None;
        }
        let fact = self.facts.get(name)?;
        fact.premises.as_ref()?;
        let mut link = fact.statement.clone();
        for arg in [a, b] {
            if link.as_forall()? != arg.sort() {
                return None;
            }
            link = link.instantiate(arg);
        }
        Some(link)
    }

    /// The caller has established this exact constructor equality in the arm.
    pub(crate) fn ordering_guard(&self, equality: &Term) -> Option<(String, Term)> {
        let Kind::Eq(call, _) = equality.kind() else {
            return None;
        };
        for name in &LINKS[..3] {
            let link = self.link(name, call)?;
            let (tag, relation) = link.as_imp()?;
            if tag == equality {
                return Some((name.to_string(), relation.clone()));
            }
        }
        None
    }

    // Ground instances are short-lived. In particular, instances discovered
    // in a private contradiction must never survive in the next obligation.
    pub(crate) fn ordering_instances(
        &self,
        facts: &mut Vec<Term>,
        target: &Term,
        used: &mut Names,
    ) {
        if !self.ordering {
            return;
        }
        let mut calls = Vec::new();
        let mut budget = 16_384;
        for term in std::iter::once(target).chain(facts.iter()) {
            if !collect(term, &mut calls, &mut budget) {
                break;
            }
        }
        for call in calls {
            for name in LINKS {
                if let Some(link) = self.link(name, &call) {
                    facts.push(link);
                    used.insert(name.into());
                }
            }
        }
    }
}

fn collect(term: &Term, calls: &mut Vec<Term>, budget: &mut usize) -> bool {
    if *budget == 0 || calls.len() == 16 {
        return false;
    }
    *budget -= 1;
    match term.kind() {
        Kind::App(name, args) => {
            // Check depth with room for the conclusion and both connectives.
            // Bound terms and quantified arguments never become ground facts.
            if name == "compare"
                && term.fits(4, budget)
                && !term.has_quantifier()
                && !calls.contains(term)
            {
                calls.push(term.clone());
            }
            args.iter().all(|arg| collect(arg, calls, budget))
        }
        Kind::Eq(a, b) | Kind::Or(a, b) | Kind::Imp(a, b) => {
            collect(a, calls, budget) && collect(b, calls, budget)
        }
        Kind::Forall(..) | Kind::Local(_) | Kind::False | Kind::Bound(_) => true,
    }
}
