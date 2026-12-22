//! The checker module: the parser, the kernel and the highlighter. It is
//! small and answers quickly, so it serves every keystroke.

mod abi;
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
/// that buffer. Returns the JSON of `caffeine_front::service::scope_source`.
///
/// # Safety
/// `ptr` must come from `caffeine_alloc(len)` and must not be used again.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn caffeine_scope(ptr: *mut u8, len: usize, offset: usize) -> *mut c_char {
    let answer = |source: &str| caffeine_front::service::scope_source(source, offset);
    // SAFETY: the caller upholds the contract of `reply`.
    unsafe { abi::reply(ptr, len, answer) }
}
