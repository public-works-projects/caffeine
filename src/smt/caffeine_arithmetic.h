#pragma once

#include "util/rational.h"

class expr;

namespace caffeine {
enum class inference_kind { derived_bound, integer_cut };

struct arithmetic_row {
    expr const* lhs;
    expr const* rhs;
    rational coefficient;
    bool negated;
};
}
