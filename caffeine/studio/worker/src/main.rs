//! The checker module: the parser, the kernel and the highlighter. It is
//! small and answers quickly, so it serves every keystroke.

mod abi;
mod outline;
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

/// Where the proofs of the source in `ptr[..len]` and their arms lie,
/// freeing that buffer.
///
/// # Safety
/// `ptr` must come from `caffeine_alloc(len)` and must not be used again.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn caffeine_outline(ptr: *mut u8, len: usize) -> *mut c_char {
    // SAFETY: the caller upholds the contract of `reply`.
    unsafe { abi::reply(ptr, len, outline::outline_json) }
}
