#include "smt/caffeine_hooks.h"

namespace {
unsigned failures = 0;
unsigned batches = 0;

void fault(const char*) noexcept {
    ++failures;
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
    if (failures != 1)
        return 1;

    {
        caffeine::exit_guard duplicate;
        duplicate.finish(outcome::complete);
        duplicate.finish(outcome::complete);
    }
    if (failures != 2)
        return 2;

    try {
        caffeine::exit_guard unwind;
        unwind.finish(outcome::complete);
        throw 0;
    }
    catch (int) {
    }
    if (failures != 3)
        return 3;

    {
        caffeine::batch_guard unexplained_remainder(1);
        unexplained_remainder.finish(outcome::complete);
    }
    if (failures != 4 || batches != 0)
        return 4;

    {
        caffeine::batch_guard accounted(2);
        accounted.attempted = 1;
        accounted.deferred = 1;
        accounted.finish(outcome::complete);
    }
    if (failures != 4 || batches != 1)
        return 5;
}
