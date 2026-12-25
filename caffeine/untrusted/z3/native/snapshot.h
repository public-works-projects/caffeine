#pragma once

#include "api/z3.h"
#include <cstddef>
#include <span>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

class app;
class expr;
class func_decl;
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
    bool m_polymorphic = false;
    std::span<sort* const> m_formal_sorts;
    std::unordered_set<std::string> m_seen_datatypes;
    std::unordered_set<func_decl*> m_seen_schemes;
    std::vector<func_decl*> m_schemes;
    std::vector<sort*> m_datatypes;

    void text(std::string_view fragment);
    void string(std::string_view value);
    void name(symbol const& value);
    void number(unsigned value);
    void separator(unsigned index);
    void expression(expr const& term, unsigned depth);
    void application(app const& term, unsigned depth);
    void word_numeral(app const& term);
    void word_extract(app const& term);
    void quantified(quantifier const& term, unsigned depth);
    void patterns(quantifier const& term, unsigned depth);
    bool sort_variable(sort* type);
    unsigned word_width(sort* type);
    void sort_name(sort* type, unsigned depth = 0);
    void schemes();
    void datatype_metadata();
    void datatype(sort* type);

public:
    struct range { std::size_t start, size; };

    snapshot_writer(Z3_context context, std::size_t limit);
    range append(expr const& term);
    std::string_view view(range bytes) const {
        return std::string_view(m_text).substr(bytes.start, bytes.size);
    }
    void append_pair(sort* from, sort* to);
    std::string finish_pairs();
    bool polymorphic() const { return m_polymorphic; }
    std::string finish();
};
}
