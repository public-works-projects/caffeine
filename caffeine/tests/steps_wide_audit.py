"""Compare Steps builtin and exhaustive spellings with 444d1dd8f."""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from steps_wide_audit_cases import alias_profile, cases


def probe(binary, path, case):
    source = case.source.encode("utf-8")
    path.write_bytes(source)
    close = source.rindex(b"close")
    previous_line = source[:close].rstrip().rsplit(b"\n", 1)[-1]
    end = len(source[:close].rstrip())
    start = end - len(previous_line.lstrip())
    response = subprocess.run(
        [str(binary), "--cursor", str(close), str(path)],
        capture_output=True, timeout=20, check=False,
    )
    if response.returncode not in (0, 1):
        raise RuntimeError(f"{binary} failed on {case.spelling}: {response.stderr!r}")
    reply = json.loads(response.stdout)
    if reply["checker"] != "steps" or reply["checked"] != (response.returncode == 0):
        raise ValueError(f"{binary} gave an inconsistent reply for {case.spelling}")
    return reply, start, end


def evidence_errors(case, reply, start, end):
    tree = reply["scope"]["tree"]
    rows = [f for f in tree["facts"] if f["span"] == {"start": start, "end": end}]
    placements = [p for p in tree["placements"] if p["span"] == {"start": start, "end": end}]
    written = [tree["facts"][i] for p in placements for i in p["facts"]]
    errors = []
    if not written:
        errors.append("the challenged line has no authored placement")
    if case.reading and any(row.get("reading") != case.reading for row in written):
        errors.append(f"expected {case.reading} on every challenged placement")
    if case.notice and not any(
        notice["code"] == case.notice for row in written for notice in row.get("notices", [])
    ):
        errors.append(f"expected {case.notice} on the challenged line")
    if case.no_warning and any(
        notice["severity"] == "warning" for row in written for notice in row.get("notices", [])
    ):
        errors.append("an ordinary cover with a used arm must not warn")
    if case.builtin and any(row.get("cited") != [] for row in written):
        errors.append("a builtin citation refers to an authored fact")
    if case.cited is not None and any(row.get("cited") != list(case.cited) for row in written):
        errors.append(f"expected cited={list(case.cited)} on the challenged line")
    if case.single_row and (len(rows) != 1 or rows != written):
        errors.append("the challenged line published extra fact occurrences")
    if case.discharged is not None and any(
        len(row.get("discharged", [])) != case.discharged for row in written
    ):
        errors.append(f"expected {case.discharged} actual assumptions discharged per placement")
    return errors


def check(binary, path, case, expected, new=False):
    reply, start, end = probe(binary, path, case)
    errors = []
    if reply["status"] != expected:
        errors.append(f"expected {expected}, got {reply['status']}")
    if not reply["checked"]:
        diagnostic = reply["error"]
        if not start <= diagnostic["span"]["start"] <= end:
            errors.append("the error is outside the challenged line")
        if errors:
            errors.append(diagnostic["message"])
    elif new and expected == "checked":
        errors.extend(evidence_errors(case, reply, start, end))
    return reply["status"], errors


def run(previous, candidate, path, aliases=False):
    report = []
    for case in cases():
        if aliases:
            case = alias_profile(case)
        before, old_errors = check(previous, path, case, case.previous)
        after, new_errors = (None, []) if candidate is None else check(
            candidate, path, case, case.candidate, new=True
        )
        label = f"{case.family}/{case.spelling}"
        result = f"{before} -> {after}" if after is not None else before
        errors = [*(f"previous: {e}" for e in old_errors), *(f"candidate: {e}" for e in new_errors)]
        print(f"{label}: {result}")
        if errors:
            print("\n".join(errors), case.source, sep="\n")
        report.append({
            "case": label, "previous": before, "candidate": after, "errors": errors,
            "expected_previous": case.previous, "expected_candidate": case.candidate,
            "source": case.source,
        })
    failures = sum(bool(row["errors"]) for row in report)
    print(f"{len(report)} spelling controls, {failures} mismatches")
    return report, failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("previous", type=Path, help="Steps executable from 444d1dd8f")
    parser.add_argument("candidate", type=Path, nargs="?", help="omit to check the previous executable only")
    parser.add_argument("--details", type=Path, help="save per-case results and complete sources as JSON")
    parser.add_argument("--aliases", action="store_true", help="check the candidate after lem/lnc unification")
    args = parser.parse_args()
    previous = args.previous.resolve(strict=True)
    candidate = args.candidate.resolve(strict=True) if args.candidate else None
    with tempfile.TemporaryDirectory(prefix="steps-wide-audit-") as scratch:
        report, failures = run(previous, candidate, Path(scratch) / "audit.caf", aliases=args.aliases)
    if args.details:
        args.details.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return int(bool(failures))


if __name__ == "__main__":
    raise SystemExit(main())
