//! For messages alone: what a refused line lacks, as far as calculating shows
//! it. No values are tried, and no line is accepted here.
use crate::Work;
use crate::plan::{How, Planner, Trouble};
use crate::poly::{Atoms, Poly, is_written};
use crate::truth::{Question, Row, Whole, questions};
use caffeine_language::syntax::{Atom, Formula, Term};
use caffeine_language::types::Symbol;

/// What is wrong with this part of the claim, as far as that is easy to see.
pub fn why<'a>(
    (how, facts, claim): (&How<'a>, &[Formula<'a>], &Formula<'a>),
    question: &Question,
    trouble: &Trouble,
    unnamed: &[Formula<'a>],
    (atoms, whole): (&mut Atoms<'a>, Whole<'_, 'a>),
    work: &mut Work,
) -> String {
    let mut said = vec![];
    let names: Vec<_> = atoms.names().iter().map(ToString::to_string).collect();
    if let Some(n) = &trouble.uneven {
        return format!(
            "The equation cannot be divided by {n} without a rest, so it cannot hold. That is `false by dividing {} by {n}`",
            facts[0]
        );
    }
    if !unnamed.is_empty() {
        let all: Vec<_> = unnamed.iter().map(|fact| format!("`{fact}`")).collect();
        said.push(match all.len() {
            1 => format!("{} is known here but not named. Name it as well", all[0]),
            _ => format!(
                "{} are known here but not named. Name them as well",
                all.join(", ")
            ),
        });
    } else if let Some(p) = &trouble.unsigned {
        let (p, turned) = (show(p, &names), "the sign turns round");
        said.push(format!(
            "`{p}` may be negative. Name a fact that says `{p} >= 0`, or `{p} <= 0`, then {turned}"
        ));
    }
    if let How::Divide(term) = how
        && question.facts == facts.len()
        && question.rows.iter().any(|row| matches!(row, Row::Zero(_)))
        && !crate::poly::is_numeral(term)
        && !said.is_empty()
        && unnamed.is_empty()
    {
        said = vec![format!(
            "`{term}` may be 0, and then nothing follows. Name a fact that says `not {term} = 0`"
        )];
    }
    // For any other term the second fact may say its sign.
    if matches!(how, How::Divide(term) if is_written(term)) && facts.len() > 1 && said.is_empty() {
        said.push(format!(
            "Only the first fact, `{}`, is divided. To divide what several facts add up to, \
             write a line for that first",
            facts[0]
        ));
    }
    if names.is_empty() && question.rows.iter().all(holds) {
        said.push("It is false".into());
    }
    if unnamed.is_empty()
        && let Some(turned) = turned((how, facts, claim), (atoms, whole), work)
    {
        said.push(turned);
    }
    said.join(". ")
}

// Whether the opposite comparison would be right.
fn turned<'a>(
    (how, facts, claim): (&How<'a>, &[Formula<'a>], &Formula<'a>),
    (atoms, whole): (&mut Atoms<'a>, Whole<'_, 'a>),
    work: &mut Work,
) -> Option<String> {
    let Formula::Atomic(Atom::Predicate(Term {
        name,
        args: Some(args),
        ..
    })) = claim
    else {
        return None;
    };
    let other = match name.text() {
        "<=" => ">=",
        "<" => ">",
        ">=" => "<=",
        ">" => "<",
        _ => return None,
    };
    if !matches!(how, How::Multiply(_) | How::Divide(_)) {
        return None;
    }
    let right = Formula::Atomic(Atom::Predicate(Term::call(
        Symbol::sign(other),
        args.clone(),
    )));
    let question = questions(facts, &right, whole, atoms, work).ok()?;
    let mut planner = Planner {
        how,
        facts,
        claim: &right,
        atoms: Atoms::default(),
        trouble: Trouble::default(),
    };
    for one in &question {
        planner.find(one, atoms, work).ok()??;
    }
    Some(format!(
        "Times or divided by a negative number the sign turns round: `{right}`"
    ))
}

// Whether a row without names is true.
fn holds(row: &Row) -> bool {
    let (Row::AtLeastZero(p) | Row::Zero(p) | Row::NotZero(p)) = row;
    p.as_number().is_some_and(|n| match row {
        Row::AtLeastZero(_) => !n.is_negative(),
        Row::Zero(_) => n.is_zero(),
        Row::NotZero(_) => !n.is_zero(),
    })
}

fn show(p: &Poly, names: &[String]) -> String {
    let mut text = String::new();
    // The number last, as people write it.
    let (plain, named): (Vec<_>, Vec<_>) = p.parts().partition(|part| part.0.is_empty());
    for (product, n) in named.into_iter().chain(plain) {
        let sign = match (text.is_empty(), n.is_negative()) {
            (true, false) => "",
            (true, true) => "-",
            (false, false) => " + ",
            (false, true) => " - ",
        };
        let mut factors = vec![];
        if product.is_empty() || !n.is_unit() {
            factors.push(n.size().to_string());
        }
        for &(atom, times) in product {
            let name = match names[atom as usize].contains(' ') {
                true => format!("({})", names[atom as usize]),
                false => names[atom as usize].clone(),
            };
            factors.push(match times {
                1 => name,
                _ => format!("{name}^{times}"),
            });
        }
        text += sign;
        text += &factors.join("*");
    }
    match text.is_empty() {
        true => "0".into(),
        false => text,
    }
}
