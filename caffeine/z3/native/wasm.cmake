# Loaded via CMAKE_PROJECT_Z3_INCLUDE. Defer until the fork has defined its
# targets, so a prebuilt Emscripten tree and the shims share internal options.
function(caffeine_wasm_bridge)
    if(NOT EMSCRIPTEN OR NOT Z3_SINGLE_THREADED OR BUILD_SHARED_LIBS)
        message(FATAL_ERROR "Caffeine needs single-threaded static Z3 for Emscripten")
    endif()
    set(native "${CMAKE_CURRENT_FUNCTION_LIST_DIR}")
    add_library(caffeine_native STATIC
        "${native}/shim.cpp" "${native}/close.cpp" "${native}/snapshot.cpp"
        "${native}/snapshot_datatypes.cpp" "${native}/typed_events.cpp"
        "${BRIDGE}/sources/caffeine-z3/src/lib.rs.cc")
    target_include_directories(caffeine_native PRIVATE "${BRIDGE}/include" "${BRIDGE}/crate")
    target_link_libraries(caffeine_native PRIVATE z3_common)
    add_dependencies(caffeine_native libz3)
endfunction()

cmake_language(DEFER CALL caffeine_wasm_bridge)
