//! The Caffeine module: the parser, the checker and the highlighter behind
//! four C exports.
//!
//! worker.js copies UTF-8 source into a buffer from `caffeine_alloc`, calls
//! `caffeine_check` or `caffeine_tokens`, reads the returned C string and
//! hands it back to `caffeine_release`.

mod check;
mod lexer;
mod tokens;

use std::ffi::{CString, c_char};

fn main() {}

/// A zeroed buffer of `len` bytes, owned by the caller until it is passed on.
#[unsafe(no_mangle)]
pub extern "C" fn caffeine_alloc(len: usize) -> *mut u8 {
    Box::into_raw(vec![0u8; len].into_boxed_slice()).cast()
}

/// Take back the buffer `ptr[..len]` and answer its text with `answer`'s JSON.
///
/// # Safety
/// `ptr` must come from `caffeine_alloc(len)` and must not be used again.
unsafe fn reply(ptr: *mut u8, len: usize, answer: fn(&str) -> String) -> *mut c_char {
    // SAFETY: the caller passes back the allocation made by `caffeine_alloc(len)`.
    let bytes = unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(ptr, len)) };
    let json = answer(&String::from_utf8_lossy(&bytes));
    // serde_json escapes NUL, so the reply has no interior NUL byte.
    CString::new(json).unwrap_or_default().into_raw()
}

/// Check the source in `ptr[..len]`, freeing that buffer. Returns JSON.
///
/// # Safety
/// `ptr` must come from `caffeine_alloc(len)` and must not be used again.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn caffeine_check(ptr: *mut u8, len: usize) -> *mut c_char {
    // SAFETY: the caller upholds the contract of `reply`.
    unsafe { reply(ptr, len, check::check_source) }
}

/// Highlighting tokens for the source in `ptr[..len]`, freeing that buffer.
///
/// # Safety
/// `ptr` must come from `caffeine_alloc(len)` and must not be used again.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn caffeine_tokens(ptr: *mut u8, len: usize) -> *mut c_char {
    // SAFETY: the caller upholds the contract of `reply`.
    unsafe { reply(ptr, len, tokens::tokens_json) }
}

/// Free a reply returned by `caffeine_check` or `caffeine_tokens`.
///
/// # Safety
/// `reply` must come from one of those and must not be used again.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn caffeine_release(reply: *mut c_char) {
    // SAFETY: the caller passes back the pointer made by `CString::into_raw`.
    drop(unsafe { CString::from_raw(reply) });
}
