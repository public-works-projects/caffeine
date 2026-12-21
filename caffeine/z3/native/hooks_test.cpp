#include "smt/caffeine_hooks.h"
#include <string_view>

namespace {
unsigned failures = 0;
unsigned batches = 0;
std::string_view last_fault;

void fault(const char* message) noexcept {
    ++failures;
    last_fault = message;
}

void batch(caffeine::outcome, unsigned, unsigned, unsigned, unsigned) noexcept {
    ++batches;
}
}

int main() {
    using caffeine::outcome;
    caffeine::observe.fault = fault;
    caffeine::observe.batch = batch;

    {
        caffeine::exit_guard omitted;
    }
    if (failures != 1 || last_fault != "solver exit omitted its observation classification")
        return 1;

    {
        caffeine::exit_guard duplicate;
        duplicate.finish(outcome::complete);
        duplicate.finish(outcome::complete);
    }
    if (failures != 2 || last_fault != "solver exit has duplicate observation classifications")
        return 2;

    try {
        caffeine::exit_guard unwind;
        unwind.finish(outcome::complete);
        throw 0;
    }
    catch (int) {
    }
    auto const unwinding = "solver unwound during observation (possible cancellation or resource exhaustion)";
    if (failures != 3 || last_fault != unwinding)
        return 3;

    try {
        caffeine::exit_guard unwind_before_classification;
        throw 0;
    }
    catch (int) {
    }
    if (failures != 4 || last_fault != unwinding)
        return 4;

    {
        caffeine::batch_guard unexplained_remainder(1);
        unexplained_remainder.finish(outcome::complete);
    }
    if (failures != 5 || last_fault != "inconsistent quantifier queue accounting" || batches != 0)
        return 5;

    {
        caffeine::batch_guard accounted(2);
        accounted.attempted = 1;
        accounted.deferred = 1;
        accounted.finish(outcome::complete);
    }
    if (failures != 5 || batches != 1)
        return 6;
}
