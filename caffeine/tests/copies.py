"""Compare live captures before and after copying through the normal CLI."""

import argparse
import json
from pathlib import Path
import subprocess


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("cli", help="Path to the matched Caffeine CLI")
parser.add_argument("--write-examples", action="store_true",
                    help="Refresh the preprocessing examples from the live fork")
args = parser.parse_args()
CLI = args.cli
EXAMPLES = Path("examples")


def inspect(text):
    result = subprocess.run(
        [CLI, "inspect", "-", "--stage", "json"],
        input=text, capture_output=True, text=True, timeout=30,
    )
    assert result.returncode == 0, (text, result.stderr)
    return json.loads(result.stdout)


def check_copies(case):
    captures = case["snapshots"]
    assert [s["name"] for s in captures] == ["Parsed", "Asserted", "Returned"]
    for snap in captures:
        assert "error" not in snap, snap
        for mode in ("ordered", "compact"):
            source = snap[mode]
            reopened = inspect(source)
            assert not reopened["checked"] and not reopened["proposal"], source
            page, = reopened["cases"]
            assert page["snapshots"], (source, page)
            parsed = page["snapshots"][0]
            assert "error" not in parsed, (source, parsed)
            if mode == "ordered":
                assert json.loads(parsed["raw"]) == json.loads(snap["raw"]), (
                    case["name"], snap["name"], source, parsed["ordered"]
                )
            else:
                assert parsed[mode] == source, (source, parsed[mode])


def example(name):
    return (EXAMPLES / (name + ".open.caf")).read_text()


def guided():
    twice = inspect(example("twice"))
    agreement = inspect(example("evalAgree"))
    adjunction = inspect(example("adjunction"))
    direct, = twice["cases"]
    var, num, binary = agreement["cases"]
    first, second = adjunction["cases"]
    assert num["checked"] and not num["solver"] and not num["snapshots"]
    assert num["solver_result"] is None and num["event_kinds"] == []
    assert "der" in var["event_kinds"] and "skolem" in binary["event_kinds"]
    assert not second["checked"] and second["dependencies"] == ["unit"]
    assert "Requested · step(f(a))" in direct["observations"]
    assert "Equality elimination · h · x ↦ v" in var["observations"]
    for solver, proof in [("x!0", "xa"), ("x!1", "xb")]:
        assert f"{solver} ↦ {proof} · proposed witness" in binary["aliases"]
    changes = binary["snapshots"][2]["changes"]
    assert any("Quantifier h" in line and "trigger groups · 4" in line for line in changes)
    assert any("Symbol x!0" in line and "fact 2" in line and "fact 3" in line for line in changes)
    assert len(binary["preview_effects"]) == 4 and not binary["effects"]
    automatic, = inspect(example("automatic"))["cases"]
    assert automatic["solver"] == "Z3 thinks the goal can fail"
    for case in [direct, var, binary, first, second, automatic]:
        assert not case["checked"] and case["solver"]
        answer = "sat" if case is automatic else "unsat"
        assert case["solver_result"] == {"answer": answer, "reason_unknown": None}
        assert len(case["event_kinds"]) == len(case["events"]) == len(case["observations"])
        assert case["query"] and "(assert " not in case["query"]
        check_copies(case)
    extra = example("twice").replace("sort A", "sort A\nconstant unused: A // unused")
    other, = inspect(extra)["cases"]
    for a, b in zip(direct["snapshots"], other["snapshots"], strict=True):
        for key in ["raw", "ordered", "compact"]:
            assert a[key] == b[key], key


    return {
        "twice": {"Direct": direct},
        "evalAgree": {"VarRef": var, "Binary": binary},
        "automatic": {"Direct": automatic},
        "adjunction": {"unit": first, "alphaMonotone": second},
    }


def preprocessing_examples(runs):
    root = EXAMPLES / "preprocessing"
    expected = {}
    for name, cases in runs.items():
        directory = root / name
        source = EXAMPLES / (name + ".open.caf")
        expected[directory / "trace.txt"] = subprocess.check_output(
            [CLI, "inspect", source, "--stage", "preprocessing"], timeout=30
        )
        for label, case in cases.items():
            for index, snap in enumerate(case["snapshots"]):
                stage = snap["name"].lower()
                for mode in ("ordered", "compact"):
                    path = directory / label / f"{index}-{stage}-{mode}.caf"
                    expected[path] = snap[mode].encode()
    for path, content in expected.items():
        if args.write_examples:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content)
        if not path.is_file() or path.read_bytes() != content:
            raise AssertionError(f"{path} differs from the fork. Review before using --write-examples")
    stale = {p for p in root.rglob("*") if p.is_file()} - expected.keys()
    if stale:
        raise AssertionError(f"Unaccounted preprocessing examples: {sorted(stale)}")
    print(f"Verified {len(expected)} preprocessing outputs")


def generated_symbols():
    arith, = inspect("""theorem t(n: Int, k: Int) {
    h: n < k
    g: n + 1 >= k
    show false
    close
}""")["cases"]
    skolem, = inspect("""sort A
predicate R(A, A)
theorem t(a: A) {
    h: forall x: A. exists y: A. R(x, y)
    show false
    close
}""")["cases"]
    check_copies(arith)
    check_copies(skolem)
    assert "*" in arith["snapshots"][1]["ordered"]
    assert "function y!0(A) -> A" in skolem["snapshots"][2]["ordered"]


if __name__ == "__main__":
    preprocessing_examples(guided())
    generated_symbols()
    print("Copy checks passed for six example queries and two generated-symbol cases")
