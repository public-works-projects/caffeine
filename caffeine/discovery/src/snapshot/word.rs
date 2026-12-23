//! R-ARITH-FW-01, FW-RANK. [SMTLIBBitVectors27], :sorts and :definition.
use serde_json::Value;

const BNUM: u64 = 1024;
// The fork's api_ast.cpp::get_decl_kind_bv reports these predicates as INTERNAL.
const INTERNAL: u64 = 49165;
const LITERAL: &str = "$word.literal.";
const ALIAS: &str = "$caffeine.user.";

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Width(u8);

impl Width {
    fn checked(value: u64) -> Result<Self, String> {
        Self::bounded(value, 64)
    }

    fn bounded(value: u64, max: u64) -> Result<Self, String> {
        if (1..=max).contains(&value) {
            Ok(Self(value as u8))
        } else {
            Err(format!("snapshot Word width must be in 1..={max}"))
        }
    }

    pub(super) fn parse(text: &str) -> Result<Self, String> {
        if decimal(text, 2) {
            Self::checked(text.parse().map_err(|_| "invalid snapshot Word width")?)
        } else {
            Err("invalid snapshot Word width".into())
        }
    }

    pub(super) fn source_sort(self) -> String {
        format!("Word[{}]", self.0)
    }

    pub(super) fn smt_sort(self) -> String {
        format!("(_ BitVec {})", self.0)
    }

    pub(super) fn bits(self) -> u64 {
        u64::from(self.0)
    }
}

pub(super) fn source_sort(sort: &str) -> Option<Width> {
    Width::parse(sort.strip_prefix("Word[")?.strip_suffix(']')?).ok()
}

pub(super) fn captured_sort(sort: &Value) -> Result<Option<Width>, String> {
    captured_sort_at_most(sort, 64)
}

pub(super) fn captured_smt_sort(sort: &Value) -> Result<Option<Width>, String> {
    captured_sort_at_most(sort, 128)
}

fn captured_sort_at_most(sort: &Value, max: u64) -> Result<Option<Width>, String> {
    let Some(width) = sort.get("word") else {
        return Ok(None);
    };
    if sort.as_object().is_none_or(|object| object.len() != 1) {
        return Err("malformed snapshot Word sort".into());
    }
    Ok(Some(Width::bounded(
        width.as_u64().ok_or("invalid snapshot Word width")?,
        max,
    )?))
}

pub(super) fn check_indexed_head(head: &Value) -> Result<(), String> {
    if let Some(indexed) = head.get("indexed") {
        let name = indexed.as_str().unwrap_or("unknown");
        Err(format!("unsupported indexed snapshot operator '{name}'"))
    } else {
        Ok(())
    }
}

#[derive(Clone, Copy)]
pub(super) struct Literal {
    pub(super) width: Width,
    payload: u128,
}

impl Literal {
    pub(super) fn read(width: Width, payload: &str) -> Result<Self, String> {
        let payload = decimal(payload, 39)
            .then(|| payload.parse::<u128>().ok())
            .flatten()
            .filter(|payload| {
                1_u128
                    .checked_shl(width.0.into())
                    .is_none_or(|limit| *payload < limit)
            })
            .ok_or("invalid or out-of-range snapshot Word payload")?;
        Ok(Self { width, payload })
    }

    pub(super) fn head(self) -> String {
        format!("{LITERAL}{}.{}", self.width.0, self.payload)
    }

    pub(super) fn source(self) -> String {
        format!("word({}, {})", self.width.0, self.payload)
    }

    pub(super) fn smt(self) -> String {
        format!("(_ bv{} {})", self.payload, self.width.0)
    }
}

fn decimal(text: &str, limit: usize) -> bool {
    !text.is_empty()
        && text.len() <= limit
        && (text.len() == 1 || !text.starts_with('0'))
        && text.bytes().all(|byte| byte.is_ascii_digit())
}

pub(super) fn literal_head(head: &str) -> Option<Literal> {
    let (width, payload) = head.strip_prefix(LITERAL)?.split_once('.')?;
    Literal::read(Width::parse(width).ok()?, payload).ok()
}

pub(super) fn captured_literal(
    head: &str,
    kind: u64,
    width: Option<Width>,
    arity: usize,
) -> Result<Option<Literal>, String> {
    if kind != BNUM {
        return Ok(None);
    }
    let width = width
        .filter(|_| arity == 0)
        .ok_or("invalid snapshot Word numeral rank")?;
    Literal::read(width, head).map(Some)
}

pub(super) struct Rank {
    pub(super) native: &'static str,
    pub(super) internal: &'static str,
    pub(super) surface: &'static str,
    kind: u64,
    predicate: bool,
}

const RANKS: [Rank; 10] = [
    rank("bvadd", "$word.add", "wordAdd", 1028, false),
    rank("bvsub", "$word.sub", "wordSub", 1029, false),
    rank("bvult", "$word.ult", "wordUlt", 1045, true),
    rank("bvslt", "$word.slt", "wordSlt", 1046, true),
    rank("bvule", "$word.ule", "wordUle", 1041, true),
    rank("bvsle", "$word.sle", "wordSle", 1042, true),
    rank("bvuaddo", "$word.uaddo", "wordUaddo", INTERNAL, true),
    rank("bvsaddo", "$word.saddo", "wordSaddo", INTERNAL, true),
    rank("bvusubo", "$word.usubo", "wordUsubo", INTERNAL, true),
    rank("bvssubo", "$word.ssubo", "wordSsubo", INTERNAL, true),
];

const fn rank(
    native: &'static str,
    internal: &'static str,
    surface: &'static str,
    kind: u64,
    predicate: bool,
) -> Rank {
    Rank {
        native,
        internal,
        surface,
        kind,
        predicate,
    }
}

impl Rank {
    pub(super) fn check(
        &self,
        inputs: impl IntoIterator<Item = Option<Width>>,
    ) -> Result<Option<Width>, String> {
        let mut inputs = inputs.into_iter();
        if let Some(Some(first)) = inputs.next()
            && inputs.next() == Some(Some(first))
            && inputs.next().is_none()
        {
            return Ok((!self.predicate).then_some(first));
        }
        Err(format!(
            "invalid snapshot rank for '{}': expected two words of the same width",
            self.native
        ))
    }

    pub(super) fn check_result(
        &self,
        inputs: impl IntoIterator<Item = Option<Width>>,
        width: Option<Width>,
        boolean: bool,
    ) -> Result<(), String> {
        if self.check(inputs)? == width && boolean == self.predicate {
            Ok(())
        } else {
            Err(format!(
                "invalid snapshot result sort for '{}'",
                self.native
            ))
        }
    }
}

pub(super) fn by_source(head: &str) -> Option<&'static Rank> {
    RANKS.iter().find(|rank| rank.surface == head)
}

pub(super) fn by_internal(head: &str) -> Option<&'static Rank> {
    RANKS.iter().find(|rank| rank.internal == head)
}

pub(super) fn reserved(head: &str) -> bool {
    matches!(head, "Word" | "word") || by_source(head).is_some()
}

pub(super) fn native(head: &str) -> bool {
    RANKS.iter().any(|rank| rank.native == head)
}

pub(super) fn captured(head: &str, kind: u64) -> Result<Option<&'static Rank>, String> {
    if let Some(rank) = RANKS.iter().find(|rank| rank.native == head) {
        if rank.kind == kind {
            return Ok(Some(rank));
        }
    } else if !RANKS
        .iter()
        .any(|rank| rank.kind == kind && kind != INTERNAL)
    {
        return Ok(None);
    }
    Err(format!("invalid Word snapshot kind {kind} for '{head}'"))
}

pub(super) fn check_declared_name(head: &str) -> Result<(), String> {
    if native(head) {
        Err(format!(
            "snapshot declaration '{head}' collides with a native Word operator"
        ))
    } else {
        Ok(())
    }
}

pub(super) fn surface_alias(raw: &str) -> Option<&str> {
    raw.strip_prefix(ALIAS).filter(|head| native(head))
}

pub(super) fn solver_alias(surface: &str) -> Option<String> {
    native(surface).then(|| format!("{ALIAS}{surface}"))
}
