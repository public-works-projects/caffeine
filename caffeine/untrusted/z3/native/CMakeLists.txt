cmake_minimum_required(VERSION 3.26)
project(CaffeineBridge LANGUAGES CXX)
add_subdirectory(../../../.. z3 EXCLUDE_FROM_ALL)
add_library(caffeine_native STATIC shim.cpp typed_events.cpp close.cpp snapshot.cpp snapshot_datatypes.cpp
    "${BRIDGE}/sources/caffeine-z3/src/lib.rs.cc")
target_include_directories(caffeine_native PRIVATE "${BRIDGE}/include" "${BRIDGE}/crate")
target_link_libraries(caffeine_native PRIVATE z3_common api extra_cmds z3_opt sat)

add_executable(caffeine_hooks_test EXCLUDE_FROM_ALL hooks_test.cpp)
target_link_libraries(caffeine_hooks_test PRIVATE z3_common)
target_include_directories(caffeine_hooks_test PRIVATE "../../../../src")

add_executable(caffeine_hooks_live_test EXCLUDE_FROM_ALL hooks_live_test.cpp)
target_link_libraries(caffeine_hooks_live_test PRIVATE caffeine_native z3_common)
target_include_directories(caffeine_hooks_live_test PRIVATE "../../../../src")
add_dependencies(caffeine_hooks_test caffeine_hooks_live_test)
enable_testing()
add_test(NAME caffeine_hooks COMMAND caffeine_hooks_test)
add_test(NAME caffeine_hooks_live COMMAND caffeine_hooks_live_test)
