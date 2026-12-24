//! The checker module: the Steps checker and its highlighter. It is small
//! and answers quickly, so it serves every keystroke.

mod abi;

use std::ffi::c_char;

fn main() {}

/// What the Steps checker says of the source in `ptr[..len]` and of the
/// state coming into byte `offset` of it, freeing that buffer. Returns the
/// JSON of `caffeine_steps::check_source`. No solver is asked.
///
/// # Safety
/// `ptr` must come from `caffeine_alloc(len)` and must not be used again.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn caffeine_steps(ptr: *mut u8, len: usize, offset: usize) -> *mut c_char {
    let answer = |source: &str| caffeine_steps::check_source(source, offset);
    // SAFETY: the caller upholds the contract of `reply`.
    unsafe { abi::reply(ptr, len, answer) }
}

/// Highlighting tokens for a source the Steps checker is to read, freeing
/// that buffer. Returns the JSON of `caffeine_steps::tokens_json`.
///
/// # Safety
/// `ptr` must come from `caffeine_alloc(len)` and must not be used again.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn caffeine_steps_tokens(ptr: *mut u8, len: usize) -> *mut c_char {
    // SAFETY: the caller upholds the contract of `reply`.
    unsafe { abi::reply(ptr, len, caffeine_steps::tokens_json) }
}
