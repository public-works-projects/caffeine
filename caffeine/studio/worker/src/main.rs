//! The checker module: the parser, the kernel and the highlighter. It is
//! small and answers quickly, so it serves every keystroke.

mod abi;
mod scope;
mod tokens;

use std::ffi::c_char;

fn main() {}

/// Check the source in `ptr[..len]`, freeing that buffer. Returns JSON.
///
/// # Safety
/// `ptr` must come from `caffeine_alloc(len)` and must not be used again.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn caffeine_check(ptr: *mut u8, len: usize) -> *mut c_char {
    // SAFETY: the caller upholds the contract of `reply`.
    unsafe { abi::reply(ptr, len, caffeine_front::service::check_source) }
}

/// Highlighting tokens for the source in `ptr[..len]`, freeing that buffer.
///
/// # Safety
/// `ptr` must come from `caffeine_alloc(len)` and must not be used again.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn caffeine_tokens(ptr: *mut u8, len: usize) -> *mut c_char {
    // SAFETY: the caller upholds the contract of `reply`.
    unsafe { abi::reply(ptr, len, tokens::tokens_json) }
}

/// The recursion groups of the source in `ptr[..len]`, with proposed
/// measures and the text they give, freeing that buffer. Returns the JSON of
/// `caffeine_front::service::termination_source`.
///
/// # Safety
/// `ptr` must come from `caffeine_alloc(len)` and must not be used again.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn caffeine_termination(ptr: *mut u8, len: usize) -> *mut c_char {
    // SAFETY: the caller upholds the contract of `reply`.
    unsafe { abi::reply(ptr, len, caffeine_front::service::termination_source) }
}

/// What is in scope at byte `offset` of the source in `ptr[..len]`, freeing
/// that buffer. Returns the JSON of `scope::scope_json`.
///
/// # Safety
/// `ptr` must come from `caffeine_alloc(len)` and must not be used again.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn caffeine_scope(ptr: *mut u8, len: usize, offset: usize) -> *mut c_char {
    let answer = |source: &str| scope::scope_json(source, offset);
    // SAFETY: the caller upholds the contract of `reply`.
    unsafe { abi::reply(ptr, len, answer) }
}

/// What the Steps checker says of the source in `ptr[..len]` and of the
/// state coming into byte `offset` of it, freeing that buffer. Returns the
/// JSON of `caffeine_steps::check_source`. Nothing else is asked: neither
/// the other checker nor a solver.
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
