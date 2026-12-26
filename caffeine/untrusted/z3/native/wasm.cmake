# Loaded via CMAKE_PROJECT_Z3_INCLUDE. Defer until the fork has defined its
# targets, so a prebuilt Emscripten tree and the shims share internal options.
function(caffeine_wasm_bridge)
    if(NOT EMSCRIPTEN OR NOT Z3_SINGLE_THREADED OR BUILD_SHARED_LIBS)
        message(FATAL_ERROR "Caffeine needs single-threaded static Z3 for Emscripten")
    endif()
    include("${CMAKE_CURRENT_FUNCTION_LIST_DIR}/bridge.cmake")
    target_link_libraries(caffeine_native PRIVATE z3_common)
    add_dependencies(caffeine_native libz3)
endfunction()

cmake_language(DEFER CALL caffeine_wasm_bridge)
