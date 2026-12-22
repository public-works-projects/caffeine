#include "close.h"

#include "cmd_context/cmd_context.h"
#include "api/api_solver.h"
#include <stdexcept>
#include <charconv>
#include <string_view>

namespace caffeine {
unsigned close_rlimit(std::string_view query) {
    constexpr std::string_view close_prefix = "; caffeine-close\n";
    if (!query.starts_with(close_prefix))
        throw std::runtime_error("missing close query header");
    query.remove_prefix(close_prefix.size());
    constexpr std::string_view prefix = "; rlimit ";
    if (!query.starts_with(prefix))
        return 1000000;
    query.remove_prefix(prefix.size());
    const auto eol = query.find('\n');
    if (eol == std::string_view::npos)
        throw std::runtime_error("missing newline after close rlimit");
    const auto* end = query.data() + eol;
    unsigned limit = 0;
    const auto parsed = std::from_chars(query.data(), end, limit);
    if (parsed.ec != std::errc{} || parsed.ptr != end || limit == 0)
        throw std::runtime_error("close rlimit must be a nonzero unsigned integer");
    return limit;
}
namespace {
void require_ok(Z3_context context) {
    const auto code = Z3_get_error_code(context);
    if (code != Z3_OK)
        throw std::runtime_error(Z3_get_error_msg(context, code));
}

struct solver_ref {
    Z3_context context;
    Z3_solver solver;
    ~solver_ref() { Z3_solver_dec_ref(context, solver); }
};

struct params_ref_guard {
    Z3_context context;
    Z3_params params;
    ~params_ref_guard() { Z3_params_dec_ref(context, params); }
};

struct stats_ref {
    Z3_context context;
    Z3_stats stats;
    ~stats_ref() { Z3_stats_dec_ref(context, stats); }
};

void configure(Z3_context context, Z3_solver solver, unsigned rlimit) {
    const auto params = Z3_mk_params(context);
    require_ok(context);
    if (!params)
        throw std::runtime_error("could not create close solver parameters");
    Z3_params_inc_ref(context, params);
    params_ref_guard guard{context, params};

    Z3_params_set_bool(context, params, Z3_mk_string_symbol(context, "auto_config"), false);
    Z3_params_set_uint(context, params, Z3_mk_string_symbol(context, "random_seed"), 0);
    Z3_params_set_uint(context, params, Z3_mk_string_symbol(context, "threads"), 1);
    Z3_params_set_uint(context, params, Z3_mk_string_symbol(context, "rlimit"), rlimit);
    Z3_solver_set_params(context, solver, params);
    require_ok(context);
}

std::string describe_result(Z3_context context, Z3_solver solver, Z3_lbool result) {
    std::string output = result == Z3_L_TRUE ? "sat\n" : result == Z3_L_FALSE ? "unsat\n" : "unknown\n";
    if (result == Z3_L_UNDEF) {
        output += ":reason-unknown ";
        if (auto const* reason = Z3_solver_get_reason_unknown(context, solver))
            output += reason;
        output += '\n';
    }
    const auto stats = Z3_solver_get_statistics(context, solver);
    require_ok(context);
    if (!stats)
        return output;
    Z3_stats_inc_ref(context, stats);
    stats_ref guard{context, stats};
    const auto count = Z3_stats_size(context, stats);
    for (unsigned i = 0; i < count; ++i) {
        auto const* key = Z3_stats_get_key(context, stats, i);
        if (key && std::string_view(key) == "rlimit count" && Z3_stats_is_uint(context, stats, i)) {
            output += "(:rlimit-count " + std::to_string(Z3_stats_get_uint_value(context, stats, i)) + ")\n";
            break;
        }
    }
    return output;
}
}

std::string solve_close(Z3_context context, char const* query, unsigned rlimit,
                        void (*snapshot)(solver const&) noexcept) {
    const auto solver = Z3_mk_simple_solver(context);
    require_ok(context);
    if (!solver)
        throw std::runtime_error("could not create close solver");
    Z3_solver_inc_ref(context, solver);
    solver_ref guard{context, solver};
    configure(context, solver, rlimit);
    Z3_solver_from_string(context, solver, query);
    require_ok(context);
    snapshot(*to_solver_ref(solver));
    const auto result = Z3_solver_check(context, solver);
    require_ok(context);
    snapshot(*to_solver_ref(solver));
    return describe_result(context, solver, result);
}
}
