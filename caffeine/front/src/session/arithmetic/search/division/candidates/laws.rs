use super::{
    BigInt, Candidate, Convention, Direction, Evidence, Expr, Pair, Sign, binary, equal, integer,
    literal,
};

pub(super) fn emit(
    rows: &mut Vec<Candidate>,
    pair: Pair<'_>,
    evidence: Evidence<'_>,
    quotient_first: bool,
    operands: &str,
) {
    let Pair { convention, n, d } = pair;
    let rule = match convention {
        Convention::Euclid => "euclid",
        Convention::Trunc => "trunc",
        Convention::Floor => "floor",
    };
    let quotient = binary(convention.quotient(), n.clone(), d.clone());
    let remainder = binary(convention.remainder(), n.clone(), d.clone());
    if let Evidence::Literal(divisor) = &evidence
        && let Some(dividend) = integer(n)
    {
        let values = signed_pair(convention, &dividend, divisor);
        let [q, r] = value_rows(rule, operands, &quotient, &remainder, values);
        rows.extend(if quotient_first { [q, r] } else { [r, q] });
    }

    let identity = equal(
        n.clone(),
        binary(
            "$int.add",
            binary("$int.mul", quotient, d.clone()),
            remainder.clone(),
        ),
    );
    let [lower, upper] = bounds(convention, d, &remainder, &evidence);
    let mut laws = [
        ("identity", Some(identity)),
        ("lower", lower),
        ("upper", upper),
    ];
    if !quotient_first {
        laws.rotate_left(1);
    }
    let suffix = match evidence {
        Evidence::Literal(_) => String::new(),
        Evidence::Earlier(reference, _) => format!(" from {reference}"),
    };
    rows.extend(laws.into_iter().filter_map(|(selector, conclusion)| {
        Some(Candidate {
            conclusion: conclusion?,
            working: format!("{rule} {selector}({operands}){suffix}"),
        })
    }));
}

fn bounds(
    convention: Convention,
    divisor: &Expr,
    remainder: &Expr,
    evidence: &Evidence<'_>,
) -> [Option<Expr>; 2] {
    let sign = match evidence {
        Evidence::Earlier(_, sign) => *sign,
        Evidence::Literal(n) if n.sign() == Sign::Minus => Direction::Negative,
        Evidence::Literal(_) => Direction::Positive,
    };
    let nonnegative = || binary("$int.le", literal("0"), remainder.clone());
    let below = |limit| binary("$int.lt", remainder.clone(), limit);
    match (convention, sign) {
        (Convention::Euclid | Convention::Floor, Direction::Positive) => {
            [Some(nonnegative()), Some(below(divisor.clone()))]
        }
        (Convention::Euclid, Direction::Negative) => {
            let magnitude = match evidence {
                Evidence::Literal(d) => literal(&d.magnitude().to_string()),
                Evidence::Earlier(..) => binary("$int.mul", literal("-1"), divisor.clone()),
            };
            [Some(nonnegative()), Some(below(magnitude))]
        }
        (Convention::Euclid, Direction::Nonzero) => [Some(nonnegative()), None],
        (Convention::Floor, Direction::Negative) => [
            Some(binary("$int.lt", divisor.clone(), remainder.clone())),
            Some(binary("$int.le", remainder.clone(), literal("0"))),
        ],
        // A divisor guard cannot select a truncating interval.
        (Convention::Trunc, _) | (Convention::Floor, Direction::Nonzero) => [None, None],
    }
}

fn value_rows(
    rule: &str,
    operands: &str,
    quotient: &Expr,
    remainder: &Expr,
    (q, r): (BigInt, BigInt),
) -> [Candidate; 2] {
    let q = q.to_string();
    let r = r.to_string();
    [("quotient", quotient, &q), ("remainder", remainder, &r)].map(
        |(selector, application, result)| Candidate {
            conclusion: equal(application.clone(), literal(result)),
            working: format!("{rule} {selector}({operands}, {q}, {r})"),
        },
    )
}

// [Boute1992] Boute, The Euclidean Definition of the Functions div and
// mod (1992), §2.4. R-ARITH-06b applies sign transforms to the Euclidean
// pair. The caller has already required a nonzero literal divisor.
fn signed_pair(convention: Convention, n: &BigInt, d: &BigInt) -> (BigInt, BigInt) {
    match convention {
        Convention::Trunc if n.sign() == Sign::Minus => {
            let (q, r) = euclidean_pair(&-n, d);
            (-q, -r)
        }
        Convention::Floor if d.sign() == Sign::Minus => {
            let (q, r) = euclidean_pair(&-n, &-d);
            (q, -r)
        }
        _ => euclidean_pair(n, d),
    }
}

fn euclidean_pair(n: &BigInt, d: &BigInt) -> (BigInt, BigInt) {
    let mut q = n / d;
    let mut r = n - &q * d;
    if r.sign() == Sign::Minus {
        if d.sign() == Sign::Minus {
            q += 1;
            r -= d;
        } else {
            q -= 1;
            r += d;
        }
    }
    (q, r)
}
