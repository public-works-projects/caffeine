//! The solver module: discovery with Z3 linked in. It is large and a query
//! can run long, so the page keeps it in a worker of its own that it can
//! terminate. Only source crosses the boundary, never SMT.

// Z3 is linked for Emscripten only; a native build has nothing to export.
#![cfg_attr(not(target_os = "emscripten"), allow(dead_code))]

mod abi;
mod first;

use std::sync::atomic::AtomicBool;

/// Whether this module has asked the solver anything yet.
static CALLED: AtomicBool = AtomicBool::new(false);

fn main() {}

/// The discovery session for the source in `ptr[..len]`, freeing that buffer.
/// Returns the JSON of `caffeine_worker::suggest_source`, with the first
/// solver call of this module marked in its trace.
///
/// # Safety
/// `ptr` must come from `caffeine_alloc(len)` and must not be used again.
#[cfg(target_os = "emscripten")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn caffeine_suggest(ptr: *mut u8, len: usize) -> *mut std::ffi::c_char {
    // SAFETY: the caller upholds the contract of `reply`.
    unsafe {
        abi::reply(ptr, len, |source| {
            first::mark(caffeine_worker::suggest_source(source), &CALLED)
        })
    }
}

/// The lines the Steps writer proposes for the source in `ptr[..len]`,
/// freeing that buffer. Returns the JSON of
/// `caffeine_worker::suggest_steps_source`, with the first solver call of
/// this module marked in its trace.
///
/// # Safety
/// `ptr` must come from `caffeine_alloc(len)` and must not be used again.
#[cfg(target_os = "emscripten")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn caffeine_suggest_steps(ptr: *mut u8, len: usize) -> *mut std::ffi::c_char {
    // SAFETY: the caller upholds the contract of `reply`.
    unsafe {
        abi::reply(ptr, len, |source| {
            first::mark(caffeine_worker::suggest_steps_source(source), &CALLED)
        })
    }
}

/// The language's bundled sort-specialization example, run here: a reply of
/// the same shape as a session's, for inspection only. The buffer is freed
/// and not read, for the example takes no text. A failed run is reported as
/// a failed solver, so the page discards this module.
///
/// # Safety
/// `ptr` must come from `caffeine_alloc(len)` and must not be used again.
#[cfg(target_os = "emscripten")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn caffeine_specialization(
    ptr: *mut u8,
    len: usize,
) -> *mut std::ffi::c_char {
    fn example(_: &str) -> String {
        let reply = caffeine_worker::specialization_example().unwrap_or_else(|error| {
            serde_json::json!({ "error": error, "cases": [], "solver_failed": true }).to_string()
        });
        // The example always runs the solver, whether or not it keeps a
        // record of the run: no later call is the first.
        let reply = first::mark(reply, &CALLED);
        CALLED.store(true, std::sync::atomic::Ordering::Relaxed);
        reply
    }
    // SAFETY: the caller upholds the contract of `reply`.
    unsafe { abi::reply(ptr, len, example) }
}
