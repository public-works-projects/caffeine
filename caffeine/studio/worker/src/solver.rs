//! The solver module: discovery with Z3 linked in. It is large and a query
//! can run long, so the page keeps it in a worker of its own that it can
//! terminate. Only source crosses the boundary, never SMT.

// Z3 is linked for Emscripten only; a native build has nothing to export.
#![cfg_attr(not(target_os = "emscripten"), allow(dead_code))]

mod abi;

fn main() {}

/// The discovery session for the source in `ptr[..len]`, freeing that buffer.
/// Returns the JSON of `caffeine_worker::suggest_source`.
///
/// # Safety
/// `ptr` must come from `caffeine_alloc(len)` and must not be used again.
#[cfg(target_os = "emscripten")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn caffeine_suggest(ptr: *mut u8, len: usize) -> *mut std::ffi::c_char {
    // SAFETY: the caller upholds the contract of `reply`.
    unsafe { abi::reply(ptr, len, caffeine_worker::suggest_source) }
}
