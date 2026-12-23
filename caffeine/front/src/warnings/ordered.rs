use caffeine_kernel::syntax::{BranchTest, Expr, Proof, ProofKind};
use std::collections::HashMap;

// TERM-SPLIT (Ordered.lean, shadowed). An earlier P rules out the
// current Q wherever Q implies P. Check implications of the tests
// themselves, without any assumptions from a target or an arm.
pub(super) fn warn(proof: &Proof, warnings: &mut Vec<String>) {
    let ProofKind::Guarded {
        test: BranchTest::Cases(guards),
        arms,
        ..
    } = &proof.body().kind
    else {
        return;
    };
    if guards.len() > BranchTest::MAX_TESTS || arms.len() != guards.len() + 1 {
        return;
    }
    let mut earlier = HashMap::new();
    // Only tested arms have a guard. The final `_` has no entry here.
    for (guard, arm) in guards.iter().zip(arms) {
        let key = Guard::new(guard);
        let weak = match key {
            Guard::Less(left, right) => earlier.get(&Guard::AtMost(left, right)),
            _ => None,
        };
        if let Some(line) = earlier.get(&key).into_iter().chain(weak).min() {
            warnings.push(format!(
                "Line {}: ordered cases guard is shadowed by the guard on line {line}.",
                arm.pos.line,
            ));
        }
        earlier.entry(key).or_insert(arm.pos.line);
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Guard<'a> {
    Other(&'a Expr),
    Less(&'a Expr, &'a Expr),
    AtMost(&'a Expr, &'a Expr),
}

impl<'a> Guard<'a> {
    fn new(expr: &'a Expr) -> Self {
        if let Expr::App(head, args) = expr
            && let [left, right] = args.as_slice()
        {
            match head.as_str() {
                "$int.lt" | "$scalar.lt" => return Self::Less(left, right),
                "$int.le" | "$scalar.le" => return Self::AtMost(left, right),
                "$int.gt" | "$scalar.gt" => return Self::Less(right, left),
                "$int.ge" | "$scalar.ge" => return Self::AtMost(right, left),
                _ => (),
            }
        }
        Self::Other(expr)
    }
}
