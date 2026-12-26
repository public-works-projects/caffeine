# The bridge to Rust, for the native and the Wasm build. What it links with is
# theirs to say. BRIDGE is the folder that `cxx_build` wrote.
set(native "${CMAKE_CURRENT_LIST_DIR}")
add_library(caffeine_native STATIC
    "${native}/shim.cpp" "${native}/typed_events.cpp" "${native}/close.cpp"
    "${native}/snapshot.cpp" "${native}/snapshot_datatypes.cpp"
    "${BRIDGE}/sources/caffeine-z3/src/lib.rs.cc")
target_include_directories(caffeine_native PRIVATE "${BRIDGE}/include" "${BRIDGE}/crate")
