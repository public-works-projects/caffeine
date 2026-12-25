//! [SMTLIBBitVectors27] and bv_decl_plugin::get_op_names at the fork pin.
//! User functions can collide even with operators the source never emits.
//! Share this term namespace across queries, copies and observations.
macro_rules! aliases {
    ($($name:literal),+ $(,)?) => {
        /// Encode an authored term that would shadow a native word operation.
        pub fn word_solver_alias(name: &str) -> Option<&'static str> {
            match name {
                $($name => Some(concat!("$caffeine.user.", $name)),)+
                _ => None,
            }
        }
    }
}

aliases!(
    "bit1",
    "bit0",
    "bvneg",
    "bvnego",
    "bvadd",
    "bvuaddo",
    "bvsaddo",
    "bvsub",
    "bvusubo",
    "bvssubo",
    "bvmul",
    "bvumulo",
    "bvsmulo",
    "bvsdiv",
    "bvsdivo",
    "bvudiv",
    "bvsrem",
    "bvurem",
    "bvsmod",
    "bvsdiv_i",
    "bvudiv_i",
    "bvsrem_i",
    "bvurem_i",
    "bvsmod_i",
    "bvule",
    "bvsle",
    "bvuge",
    "bvsge",
    "bvult",
    "bvslt",
    "bvugt",
    "bvsgt",
    "bvand",
    "bvor",
    "bvnot",
    "bvxor",
    "bvnand",
    "bvnor",
    "bvxnor",
    "concat",
    "sign_extend",
    "zero_extend",
    "extract",
    "repeat",
    "bvredor",
    "bvredand",
    "bvcomp",
    "bvshl",
    "bvlshr",
    "bvashr",
    "rotate_left",
    "rotate_right",
    "bit2bool",
    "ubv_to_int",
    "sbv_to_int",
    "int_to_bv",
    "bvumul_noovfl",
    "bvsmul_noovfl",
    "bvsmul_noudfl",
    "bvsdiv0",
    "bvudiv0",
    "bvsrem0",
    "bvurem0",
    "bvsmod0",
    "ext_rotate_left",
    "ext_rotate_right",
    "int2bv",
    "bv2int",
    "bv2nat",
    "mkbv",
);

/// Decode only aliases emitted for native word operators.
pub fn word_surface_alias(name: &str) -> Option<&str> {
    name.strip_prefix("$caffeine.user.")
        .filter(|s| word_solver_alias(s).is_some())
}

const OPERATORS: [(&str, &str); 10] = [
    ("wordAdd", "$word.add"),
    ("wordSub", "$word.sub"),
    ("wordUlt", "$word.ult"),
    ("wordSlt", "$word.slt"),
    ("wordUle", "$word.ule"),
    ("wordSle", "$word.sle"),
    ("wordUaddo", "$word.uaddo"),
    ("wordSaddo", "$word.saddo"),
    ("wordUsubo", "$word.usubo"),
    ("wordSsubo", "$word.ssubo"),
];

pub fn operator(head: &str) -> Option<&'static str> {
    OPERATORS
        .iter()
        .find(|(_, key)| *key == head)
        .map(|(name, _)| *name)
}

pub fn rank(source: &str) -> Option<&'static str> {
    OPERATORS
        .iter()
        .find(|(name, _)| *name == source)
        .map(|(_, key)| *key)
}

pub fn reserved(name: &str) -> bool {
    matches!(name, "Word" | "word" | "$word")
        || name.starts_with("Word[")
        || name.starts_with("$word.")
        || rank(name).is_some()
}
