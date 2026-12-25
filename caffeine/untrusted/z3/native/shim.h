#pragma once

#include "rust/cxx.h"
#include <exception>

namespace rust::behavior {
template <class Try, class Fail>
void trycatch(Try&& run, Fail&& fail) noexcept {
    try {
        run();
    }
    catch (const std::exception& error) {
        fail(error.what());
    }
    catch (...) {
        fail("unexpected native Z3 exception");
    }
}
}

rust::String solve_query(rust::Str input, rust::Vec<rust::String>& assertions,
                        rust::Vec<rust::String>& events);
