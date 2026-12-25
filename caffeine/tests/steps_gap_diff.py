"""Compare real Steps checkers on every recorded be29bf9aa loss and a fixed sample."""

import argparse
import base64
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path

from steps_gap_cases import controls
from steps_gap_probe import probe


FIXTURE = Path(__file__).resolve().with_name("steps_gap_corpus.b85")
FIXTURE_SHA256 = "16e11da6e1b4b1ae3a4e084c187141b5aa3b55594df1da59b2ed53100a254c5f"
LOSS_COUNTS = {"constant-part": 11257, "citation": 1361, "other-loss": 436}


def load(path):
    raw = path.read_bytes()
    if path.suffix == ".b85":
        raw = gzip.decompress(base64.b85decode(b"".join(raw.splitlines())))
    if path.suffix == ".gz":
        raw = gzip.decompress(raw)
    data = [json.loads(line) for line in raw.splitlines()]
    if data and "format" in data[0]:
        header = data.pop(0)
        if header["format"] != 1 or header["old"] != "3ac305360" or header["base"] != "be29bf9aa":
            raise ValueError("Unknown Steps gap corpus")
    if path == FIXTURE:
        counts = Counter(case["kind"] for case in data if case["kind"] != "sample")
        if counts != LOSS_COUNTS:
            raise ValueError(f"Frozen loss counts changed: {counts}")
        digest = hashlib.sha256(raw).hexdigest()
        if digest != FIXTURE_SHA256:
            raise ValueError(f"Unexpected frozen corpus SHA-256 {digest}")
        print(f"Corpus SHA-256 {digest}", flush=True)
    return data


def outcome_issues(case, before, after, verify_base):
    old, _ = before
    candidate, message = after
    issues = []
    if old != case["old"]:
        issues.append(f"old verdict changed from {case['old']} to {old}")
    if verify_base and "base" in case:
        if after != (case["base"], case["base_message"]):
            issues.append(f"be29bf9aa no longer reproduces the recorded refusal: {message}")
    if candidate == "+" and case.get("entails") is False:
        issues.append("accepted a sampled claim with a propositional countermodel")
    if case.get("expected") == "-" and candidate != "-":
        issues.append("a refusal control failed")
    return issues


def check(args, cases):
    old = probe(args.old, cases, jobs=args.jobs, use_batch=args.batch or args.old_batch)
    new = probe(args.candidate, cases, jobs=args.jobs, use_batch=args.batch or args.candidate_batch)
    counts = Counter()
    remaining = []
    failures = []
    for case, before, after in zip(cases, old, new, strict=True):
        counts[case["kind"], before[0], after[0]] += 1
        issues = outcome_issues(case, before, after, args.verify_base)
        record = {**case, "before": before[0], "after": after[0], "diagnostic": after[1]}
        if issues:
            failures.append({**record, "issues": issues})
        if (before[0] == "+" or case.get("expected") == "+") and after[0] != "+":
            remaining.append(record)
    return counts, remaining, failures


def report(args, counts, remaining, failures):
    for (kind, before, after), count in sorted(counts.items()):
        print(f"{kind}: {before} -> {after}: {count:,}")
    print(f"{len(remaining):,} required successes remain open or rejected; "
          f"{len(failures):,} baseline, soundness or refusal-control mismatches")
    for row in [*failures[:6], *remaining[:6]]:
        issue = "; ".join(row.get("issues", [])) or row["diagnostic"]
        print(f"{row['corpus']}:{row['line']}: {issue}")
    if args.details is not None:
        with args.details.open("w", encoding="utf-8") as stream:
            for row in [*failures, *remaining]:
                print(json.dumps(row, separators=(",", ":")), file=stream)
    return int(bool(failures) or bool(remaining and not args.audit))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("old", type=Path, help="3ac305360 checker")
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--fixture", default=FIXTURE, type=Path)
    parser.add_argument("--kind", action="append", help="run only the named group (repeatable)")
    parser.add_argument("--batch", action="store_true", help="both executables implement steps_gap_batch.rs")
    parser.add_argument("--old-batch", action="store_true")
    parser.add_argument("--candidate-batch", action="store_true")
    parser.add_argument("--verify-base", action="store_true", help="check the frozen be29bf9aa refusal evidence")
    parser.add_argument("--audit", action="store_true", help="report remaining losses without failing for them")
    parser.add_argument("--details", type=Path, help="write outstanding cases as JSONL")
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    args.old = args.old.resolve(strict=True)
    args.candidate = args.candidate.resolve(strict=True)
    cases = [*load(args.fixture.resolve()), *controls()]
    if args.kind:
        cases = [case for case in cases if case["kind"] in args.kind]
        if not cases:
            parser.error("no matching test cases")
    return report(args, *check(args, cases))


if __name__ == "__main__":
    raise SystemExit(main())
