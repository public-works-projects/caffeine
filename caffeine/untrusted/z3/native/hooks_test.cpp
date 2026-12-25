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
    using caffeine::site;
    caffeine::audit_report report{fault};
    caffeine::audit = &report;
    caffeine::observe.batch = batch;

    {
        caffeine::exit_guard omitted(site::der_pass);
    }
    if (failures != 1 || last_fault != "solver exit omitted its observation classification")
        return 1;

    {
        caffeine::exit_guard duplicate(site::skolem_process);
        duplicate.finish(outcome::complete);
        duplicate.finish(outcome::complete);
    }
    if (failures != 2 || last_fault != "solver exit has duplicate observation classifications")
        return 2;

    try {
        caffeine::exit_guard unwind(site::qi_instance);
        unwind.finish(outcome::complete);
        throw 0;
    }
    catch (int) {
    }
    auto const unwinding = "solver unwound during observation (possible cancellation or resource exhaustion)";
    if (failures != 3 || last_fault != unwinding)
        return 3;

    try {
        caffeine::exit_guard unwind_before_classification(site::der_apply);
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
    if (report.balanced() || report.failures != 5)
        return 6;

    report = {fault};
    {
        caffeine::batch_guard accounted(2);
        accounted.attempt();
        accounted.defer();
        accounted.finish(outcome::complete);
    }
    if (failures != 5 || batches != 1 || !report.balanced())
        return 7;
}
