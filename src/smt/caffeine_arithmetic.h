#pragma once

#include "util/rational.h"

class expr;

namespace caffeine {
struct arithmetic_row {
    expr const* lhs;
    expr const* rhs;
    rational coefficient;
    bool negated;
};
}
