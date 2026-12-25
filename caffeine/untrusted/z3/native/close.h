#pragma once

#include "api/z3.h"
#include <string>
#include <string_view>

class solver;

namespace caffeine {
unsigned close_rlimit(std::string_view query);
std::string solve_close(Z3_context context, char const* query, unsigned rlimit,
                        void (*snapshot)(solver const&) noexcept);
}
