#pragma once

#include "api/z3.h"
#include <cstddef>
#include <string>
#include <string_view>

class app;
class expr;
class quantifier;
class symbol;

namespace caffeine {
class snapshot_writer {
    Z3_context m_context;
    std::size_t m_limit;
    std::string m_text;
    bool m_empty = true;

    void text(std::string_view fragment);
    void string(std::string_view value);
    void name(symbol const& value);
    void number(unsigned value);
    void separator(unsigned index);
    void expression(expr const& term, unsigned depth);
    void application(app const& term, unsigned depth);
    void quantified(quantifier const& term, unsigned depth);
    void patterns(quantifier const& term, unsigned depth);

public:
    snapshot_writer(Z3_context context, std::size_t limit);
    void append(expr const& term);
    std::string finish();
};
}
