#pragma once

#include "api/z3.h"
#include <cstddef>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

class app;
class expr;
class quantifier;
class sort;
class symbol;

namespace caffeine {
struct unsupported_snapshot_sort {};
class snapshot_writer {
    Z3_context m_context;
    std::size_t m_limit;
    std::string m_text;
    bool m_empty = true;
    std::unordered_set<sort*> m_seen_datatypes;
    std::vector<sort*> m_datatypes;

    void text(std::string_view fragment);
    void string(std::string_view value);
    void name(symbol const& value);
    void number(unsigned value);
    void separator(unsigned index);
    void expression(expr const& term, unsigned depth);
    void application(app const& term, unsigned depth);
    void quantified(quantifier const& term, unsigned depth);
    void patterns(quantifier const& term, unsigned depth);
    void sort_name(sort* type);
    void datatype_metadata();
    void datatype(sort* type);

public:
    snapshot_writer(Z3_context context, std::size_t limit);
    void append(expr const& term);
    std::string finish();
};
}
