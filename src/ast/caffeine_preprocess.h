#pragma once

class ast_manager;
class expr;
class quantifier;
class app;

namespace caffeine {
// Observers borrow the actual solver objects only for the call.
struct preprocessing_hooks {
    void (*parsed)(ast_manager&, unsigned, expr* const*) noexcept = nullptr;
    void (*der)(ast_manager&, quantifier const&, unsigned, expr const&) noexcept = nullptr;
    void (*skolem)(ast_manager&, quantifier const&, unsigned, app const&) noexcept = nullptr;
};

inline thread_local preprocessing_hooks preprocess;
}
