"""Compare the old and candidate caffeine-steps binaries on the same source."""

import argparse
from collections import Counter
from dataclasses import dataclass, field
import hashlib
import json
from multiprocessing import Pool
import os
from pathlib import Path
import subprocess
import tempfile

import steps_wide_cases
import steps_wide_formula
from steps_wide_cases import hand, sweep


# Case counts and ordered verdict fingerprints from the native review at 3ac305360.
CORPORA = (
    ("hand", hand, (28, 97, 0, 28, 97, 35),
     "3115fe1d034da65427df2ed005ea96c3dcc2844d32c5576451988fe9fb15a56b"),
    ("sweep", sweep, (11600, 122596, 2898, 8702, 97770, 22194),
     "cfea96e464eb43f9e84ca15e858ba041b8d98c618a4d75e2d7770e401cd0fd83"),
)


def verdict(binary, path, trial):
    path.write_text(trial.source, encoding="utf-8")
    result = subprocess.run(
        [binary, "--cursor", "0", str(path)], capture_output=True, timeout=20, check=False
    )
    try:
        if result.returncode not in (0, 1):
            raise ValueError(f"CLI exit {result.returncode}")
        reply = json.loads(result.stdout)
        checked = result.returncode == 0
        if reply["checker"] != "steps" or reply["checked"] is not checked:
            raise ValueError("Inconsistent Steps reply")
        if checked:
            return "+", ""
        diagnostic = reply["error"]
        position = diagnostic["span"]["start"]
        start = len(trial.prefix.encode("utf-8"))
        end = start + len(trial.tail.splitlines()[0].encode("utf-8"))
        letter = "-" if start <= position <= end else "E"
        return letter, f"{reply['status']} at byte {position}: {diagnostic['message']}"
    except (ValueError, KeyError, TypeError) as exc:
        raise RuntimeError(f"{binary} rejected the harness input at {path}: {exc}\n"
                           f"{result.stderr.decode(errors='replace')}\n{trial.source}") from exc


def run_family(job):
    binary, scratch, trials = job
    path = Path(scratch) / f"line-{os.getpid()}.caf"
    return tuple(verdict(binary, path, trial) for trial in trials)


def run(pool, binary, scratch, groups):
    jobs = ((binary, scratch, family.trials) for family in groups)
    return pool.imap(run_family, jobs, chunksize=4)


def counts(vectors):
    retained = [v for v in vectors if "E" not in v]
    return (
        len(vectors), sum(map(len, vectors)), len(vectors) - len(retained),
        len(retained), sum(map(len, retained)), sum(v.count("+") for v in retained),
    )


def file_digest(path):
    with Path(path).open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def cache_key(old):
    paths = (old, __file__, steps_wide_cases.__file__, steps_wide_formula.__file__)
    return [file_digest(path) for path in paths]


def read_baseline(pool, old, scratch, cache):
    key = cache_key(old)
    if cache is not None and cache.is_file():
        saved = json.loads(cache.read_text(encoding="utf-8"))
        if saved["key"] == key:
            return saved["verdicts"]
    baseline = {}
    for name, generate, _, _ in CORPORA:
        print(f"Running old Steps on {name}", flush=True)
        baseline[name] = [
            "".join(letter for letter, _ in outcomes)
            for outcomes in run(pool, old, scratch, generate())
        ]
    check_baseline(baseline)
    if cache is not None:
        cache.write_text(json.dumps({"key": key, "verdicts": baseline}), encoding="utf-8")
    return baseline


def check_baseline(baseline):
    for name, _, expected, digest in CORPORA:
        vectors = baseline[name]
        actual = counts(vectors)
        if actual != expected:
            raise ValueError(f"{name} baseline changed: got {actual}, expected {expected} "
                             "(generated families, programs, excluded families, "
                             "retained families, programs, checked)")
        if hashlib.sha256("\n".join(vectors).encode()).hexdigest() != digest:
            raise ValueError(f"{name} differs from the old Steps verdict vector")


def families_with_baseline(generate, baseline):
    for family, letters in zip(generate(), baseline, strict=True):
        if len(family.trials) != len(letters):
            raise ValueError("Generated spellings do not match the old verdict vector")
        # The old checker must reach the challenged line in every spelling.
        # The comparison keeps the complete eligible family or none of it.
        if "E" not in letters:
            yield family, letters


@dataclass
class Summary:
    checked: int = 0
    lost: int = 0
    outside: int = 0
    gains: Counter = field(default_factory=Counter)
    examples: dict = field(default_factory=dict)
    failures: list = field(default_factory=list)

    def record(self, kind, trial, old, new, reason):
        self.checked += new == "+"
        self.lost += old == "+" and new != "+"
        self.outside += new == "E"
        if old == "-" and new == "+":
            self.gains[kind] += 1
            self.examples.setdefault(kind, trial.source)
        if (old == "+" and new != "+" or new == "E") and len(self.failures) < 8:
            self.failures.append({"kind": kind, "old": old, "new": new, "reason": reason,
                                  "source": trial.source})

    def report(self):
        return {"checked": self.checked, "lost": self.lost, "outside": self.outside,
                "gains": dict(self.gains), "examples": self.examples, "failures": self.failures}

    def add(self, other):
        self.checked += other.checked
        self.lost += other.lost
        self.outside += other.outside
        self.gains.update(other.gains)
        for kind, example in other.examples.items():
            self.examples.setdefault(kind, example)
        self.failures.extend(other.failures[:8 - len(self.failures)])


def compare_family(job):
    new, scratch, family, old = job
    outcomes = run_family((new, scratch, family.trials))
    summary = Summary()
    for trial, before, (after, reason) in zip(family.trials, old, outcomes, strict=True):
        summary.record(family.kind, trial, before, after, reason)
    return summary


def compare(pool, new, scratch, generate, baseline):
    summary = Summary()
    jobs = ((new, scratch, family, old) for family, old in families_with_baseline(generate, baseline))
    for group in pool.imap(compare_family, jobs, chunksize=4):
        summary.add(group)
    return summary


def run_comparison(args, pool, scratch, baseline):
    report = {}
    failed = False
    for name, generate, expected, _ in CORPORA:
        excluded, families, total, old = expected[2:]
        print(f"{name}: {total:,} programs, {old:,} checked by old Steps", flush=True)
        if excluded:
            print(f"  {families:,} retained families, {excluded:,} excluded by old prefix controls",
                  flush=True)
        if args.new is None:
            continue
        summary = compare(pool, str(args.new), scratch, generate, baseline[name])
        report[name] = summary.report()
        print(f"  {summary.checked:,} checked by candidate, {summary.lost:,} lost, "
              f"{sum(summary.gains.values()):,} newly checked, "
              f"{summary.outside:,} unexpected failures outside the comparison line", flush=True)
        for failure in summary.failures:
            print(f"{failure['kind']}: {failure['reason']}\n{failure['source']}")
        failed |= bool(summary.lost or summary.outside)
    if args.details is not None:
        args.details.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return int(failed)


def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("old", type=Path, help="Steps executable from 3ac305360")
    parser.add_argument("new", type=Path, nargs="?", help="candidate executable (omit for baseline only)")
    parser.add_argument("--old-cache", type=Path, help="reuse old results keyed by executable and test sources")
    parser.add_argument("--details", type=Path, help="JSON counts and a source example per gain kind")
    parser.add_argument("--jobs", type=int, default=min(16, os.cpu_count() or 1))
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    args.old = args.old.resolve(strict=True)
    if args.new is not None:
        args.new = args.new.resolve(strict=True)
    return args


def main():
    args = arguments()
    with tempfile.TemporaryDirectory(prefix="steps-wide-") as scratch, Pool(args.jobs) as pool:
        baseline = read_baseline(pool, str(args.old), scratch, args.old_cache)
        check_baseline(baseline)
        return run_comparison(args, pool, scratch, baseline)


if __name__ == "__main__":
    raise SystemExit(main())
