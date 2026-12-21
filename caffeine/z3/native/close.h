#pragma once

#include "api/z3.h"
#include <string>

class solver;

namespace caffeine {
std::string solve_close(Z3_context context, char const* query, unsigned rlimit,
                        void (*snapshot)(solver const&) noexcept);
}
