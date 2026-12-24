"""Compare Steps alias spellings and replay evidence against a353e1ca2."""

import argparse
import json
from pathlib import Path
import tempfile

from steps_wide_audit import probe
from steps_wide_audit_alias_cases import families, incomplete


def outcome(binary, path, case, expected):
    report, start, end = probe(binary, path, case)
    actual = report["status"]
    issues = []
    if actual != expected:
        issues.append(f"expected {expected}, got {actual}")
    if not report["checked"]:
        diagnostic = report["error"]
        if not start <= diagnostic["span"]["start"] <= end:
            issues.append("the error is outside the challenged line")
        if issues:
            issues.append(diagnostic["message"])
    return report, {"start": start, "end": end}, issues


def normalized(value):
    # The authored reason and byte ranges may differ. Keep all proof IDs,
    # scope membership, partners, notices, placements and goal witnesses.
    if isinstance(value, list):
        return [normalized(item) for item in value]
    if isinstance(value, dict):
        return {
            key: normalized(item) for key, item in value.items()
            if key not in {"span", "start", "end", "reason"}
        }
    return value


def evidence(family, report, span):
    if not report["checked"]:
        if family.name.endswith("/unrelated") and "plays no part" not in report["error"]["message"]:
            return ["an unrelated reason should be refused for lack of participation"]
        return []
    tree = report["scope"]["tree"]
    found = [p for p in tree["placements"] if p["span"] == span]
    if len(found) != 1 or len(found[0]["facts"]) != 1:
        return ["expected exactly one authored placement for this line"]
    row = tree["facts"][found[0]["facts"][0]]
    if family.name.rsplit("/", 1)[-1] != "common-result" and row.get("reading") != "wide":
        return ["identity and pivot uses must have the Wide reading"]
    expected = tree["placements"][-2]["facts"] if family.seeded else []
    if row.get("cited") != expected:
        return [f"expected cited={expected}, got {row.get('cited')}"]
    return []


def compare(previous, candidate, path, group, family=None):
    rows = []
    reference = None
    for case in group:
        before, _, old_issues = outcome(previous, path, case, case.previous)
        after = None
        new_issues = []
        if candidate is not None:
            report, span, new_issues = outcome(candidate, path, case, case.candidate)
            after = report["status"]
            if family is not None and not new_issues:
                new_issues.extend(evidence(family, report, span))
                snapshot = normalized(report["scope"]["tree"])
                if reference is None:
                    reference = snapshot
                elif snapshot != reference:
                    new_issues.append("the candidate evidence differs from the lem spelling")
        errors = [*(f"previous: {e}" for e in old_issues), *(f"candidate: {e}" for e in new_issues)]
        rows.append({
            "case": f"{case.family}/{case.spelling}", "previous": before["status"],
            "candidate": after, "expected_previous": case.previous,
            "expected_candidate": case.candidate, "errors": errors, "source": case.source,
        })
    return rows


def run(previous, candidate, path):
    report = []
    for family in families():
        report.extend(compare(previous, candidate, path, family.variants(), family))
    report.extend(compare(previous, candidate, path, incomplete()))
    for row in report:
        change = row["previous"]
        if row["candidate"] is not None:
            change += f" -> {row['candidate']}"
        print(f"{row['case']}: {change}")
        if row["errors"]:
            print("\n".join(row["errors"]), row["source"], sep="\n")
    failures = sum(bool(row["errors"]) for row in report)
    print(f"{len(report)} spelling controls, {failures} mismatches")
    return report, failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("previous", type=Path, help="Steps executable from a353e1ca2")
    parser.add_argument("candidate", type=Path, nargs="?", help="omit to check the previous executable only")
    parser.add_argument("--details", type=Path, help="write the outcomes and source for every spelling as JSON")
    args = parser.parse_args()
    previous = args.previous.resolve(strict=True)
    candidate = args.candidate.resolve(strict=True) if args.candidate else None
    with tempfile.TemporaryDirectory(prefix="steps-wide-alias-audit-") as scratch:
        report, failures = run(previous, candidate, Path(scratch) / "audit.caf")
    if args.details:
        args.details.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return int(bool(failures))


if __name__ == "__main__":
    raise SystemExit(main())
