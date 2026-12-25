//! Every choice about how a found proof reads. The search asks these
//! names and holds no taste of its own, so a choice flips in one place.
//! None of them can make a wrong proof pass: the checker replays the text.
#![allow(dead_code, reason = "a choice that is not picked stays available")]

/// Where the rules that a proof uses come onto the page.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Rules {
    /// Each by the first line that uses it, as `forwards` and `backwards` say.
    AtStep,
    /// All of them first, each in the form it is used in, then a blank
    /// line. The argument after it cites facts and these lines only.
    First,
}

/// How a rule comes onto the page when a line uses it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Rule {
    /// `Q(a) by pq(a)`
    Cited,
    /// `P(a) implies Q(a) by pq(a)`, then `Q(a) by P(a)`
    Stated,
}

/// The same for a rule that a line uses from its result back to a condition.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Back {
    Cited,
    /// `(P and Q) implies R by pqr`, then `not Q by P and not R`
    Stated,
    /// `(P and not R) implies not Q by pqr`, then `not Q by P and not R`
    Turned,
}

/// What shows that a case S cannot be.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Impossible {
    /// `if S { .. false by lnc(X) }`
    Block,
    /// the two rules, then `not S by lnc(X)`
    Named,
}

/// What a line cites that is left over when an "or" loses its other sides.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Narrowed {
    Or,
    Exclusions,
}

/// Several cases for the same goal.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Several {
    /// One `if` block each, then `F by A or B`.
    Apart,
    /// `cases { A { .. } B { .. } else { .. } }`. What every case says
    /// holds after the block, so no line closes it.
    Lifted,
}

#[derive(Clone, Copy)]
pub(super) struct Style {
    pub rules: Rules,
    /// The same for a rule that only one case uses. An instance speaks of
    /// the parameters of the proof alone, so it could always come first.
    pub rules_of_one_case: Rules,
    /// Not read where rules come first, since that states every rule.
    pub forwards: Rule,
    pub backwards: Back,
    /// For a rule with one condition.
    pub backwards_single: Back,
    pub impossible: Impossible,
    pub narrowed: Narrowed,
    /// Rules that reach the goal in every case are stated in a row and
    /// closed by one "or", without a block.
    pub flat_cases: bool,
    /// The conditions of rules for one goal are its cases, where several
    /// "or"s together leave nothing else.
    pub covering_cases: bool,
    /// The cases of such a closing "or" each get an `assume`.
    pub assumed_cases: bool,
    /// Arms stop at a fact they share. What follows from it comes once.
    pub joined_arms: bool,
    /// One list of cases in place of cases in an `else`.
    /// Only with `Several::Lifted`.
    pub ladder: bool,
    pub several: Several,
    /// A plain yes or no is `if P { .. } else { .. }`, not a list of cases.
    pub yes_no_as_if: bool,
    /// A case of one line goes on the line of its heading, up to this width.
    pub one_line_case: usize,
    /// A goal that `close` reads off the page still gets its own line.
    pub restated_goal: bool,
}

impl Style {
    pub fn lifts(&self) -> bool {
        self.several == Several::Lifted
    }
}

pub(super) const STYLE: Style = Style {
    rules: Rules::First,
    rules_of_one_case: Rules::AtStep,
    forwards: Rule::Cited,
    backwards: Back::Turned,
    backwards_single: Back::Stated,
    impossible: Impossible::Block,
    narrowed: Narrowed::Exclusions,
    flat_cases: false,
    covering_cases: true,
    assumed_cases: false,
    joined_arms: true,
    ladder: true,
    several: Several::Lifted,
    yes_no_as_if: true,
    one_line_case: 80,
    restated_goal: false,
};

/// Tried in order. The later ones find what the first cannot write.
pub(super) const ORDER: [Style; 3] = [
    STYLE,
    PLAIN,
    Style {
        flat_cases: !STYLE.flat_cases,
        several: Several::Apart,
        ..PLAIN
    },
];

const PLAIN: Style = Style {
    rules: Rules::AtStep,
    backwards: Back::Stated,
    ladder: false,
    covering_cases: false,
    ..STYLE
};

/// What a reader pays for each thing on the page. Of several blocks that
/// prove the same goal the cheapest is written.
pub(super) mod price {
    pub const LINE: f64 = 1.0;
    pub const ATOM: f64 = 0.15;
    pub const FALSE: f64 = 2.5;
    pub const INDIRECT: f64 = 0.5;
    pub const BLOCK: f64 = 2.5;
    /// A split on an atom that no stated "or" announces.
    pub const UNANNOUNCED: f64 = 1.5;
    pub const GUARD_ATOM: f64 = 0.5;
    pub const CASE: f64 = 0.4;
    /// Cases that are complete, but not as one two-way split after another.
    pub const UNCLEAR_CASES: f64 = 6.0;
}

/// What the heading of a `match` calls a part. The first free one is taken.
pub(super) fn short_names(part: &str) -> impl Iterator<Item = String> + '_ {
    let letter: String = part.chars().take(1).collect();
    let more = (2..).map({
        let letter = letter.clone();
        move |i| format!("{letter}{i}")
    });
    std::iter::once(letter).chain(more)
}

/// How deep blocks may nest, and how many equations of a chain one line
/// may use. Equal arguments of one term are one step, however many.
pub(super) const DEPTH: usize = 4;
pub(super) const LINKS: usize = 3;
