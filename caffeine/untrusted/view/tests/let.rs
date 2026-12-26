//! `let m = v` in a proof: a name that is short for a value, and nothing that
//! a line could cite.
#![forbid(unsafe_code)]
mod answers;

#[test]
fn whole_examples_keep_their_answers() {
    answers::answered("let", 16);
}
