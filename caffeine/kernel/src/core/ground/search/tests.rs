use super::{Budget, Clause, Lit, Problem, assign_unit, inspect};

const VALUES: [Option<bool>; 3] = [None, Some(false), Some(true)];

fn bit(total: usize, id: usize) -> bool {
    total & (1 << id) != 0
}

fn extends(a: &[Option<bool>], total: usize) -> bool {
    a.iter()
        .enumerate()
        .all(|(id, value)| value.is_none_or(|value| bit(total, id) == value))
}

#[test]
fn decisions_preserve_satisfying_extensions_in_all_three_literal_clauses() {
    for size in 0..=3 {
        for input in 0..6usize.pow(size) {
            let mut code = input;
            let clause: Vec<_> = (0..size)
                .map(|_| {
                    let digit = code % 6;
                    code /= 6;
                    Lit(digit / 2, digit % 2 != 0)
                })
                .collect();
            for choices in 0..27 {
                let before = [
                    VALUES[choices % 3],
                    VALUES[choices / 3 % 3],
                    VALUES[choices / 9],
                ];
                let result = inspect(&clause, &before);
                let mut after = before;
                if let Clause::Unit(lit @ Lit(id, sign)) = result {
                    assert_eq!(before[id], None);
                    assert!(clause.iter().any(|l| l.0 == id && l.1 == sign));
                    assign_unit(&mut after, lit);
                    assert_eq!(after[id], Some(sign));
                }
                for total in 0..8 {
                    if clause.iter().any(|&Lit(id, sign)| bit(total, id) == sign) {
                        assert_eq!(extends(&after, total), extends(&before, total));
                        assert!(!matches!(result, Clause::Conflict) || !extends(&before, total));
                    }
                }
            }
        }
    }
}

#[test]
fn two_unset_literals_and_budget_exhaustion_are_not_conflicts() {
    let mut problem = Problem::new();
    problem.clauses = vec![vec![Lit(0, true), Lit(1, true)]];
    let mut assignment = [None, None];
    assert!(matches!(
        inspect(&problem.clauses[0], &assignment),
        Clause::NoAction
    ));
    assert!(problem.propagate(&mut assignment, &mut Budget(0)).is_err());
    assert_eq!(problem.propagate(&mut assignment, &mut Budget(3)), Ok(true));
    assert_eq!(assignment, [None, None]);

    problem.clauses = vec![vec![]];
    assert!(problem.propagate(&mut assignment, &mut Budget(0)).is_err());
    assert_eq!(
        problem.propagate(&mut assignment, &mut Budget(1)),
        Ok(false)
    );
}
