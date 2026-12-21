"""Compare live captures before and after copying through the normal CLI."""

import json
from pathlib import Path
import subprocess
import sys


CLI = sys.argv[1]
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
    assert not second["checked"] and second["dependencies"] == ["unit"]
    assert "Requested · step(f(a))" in direct["observations"]
    assert "Equality elimination · h · x ↦ v" in var["observations"]
    for solver, proof in [("x!0", "xa"), ("x!1", "xb")]:
        assert f"{solver} ↦ {proof} · proposed witness" in binary["aliases"]
    changes = binary["snapshots"][2]["changes"]
    assert any("Quantifier h" in line and "trigger groups · 4" in line for line in changes)
    assert any("Symbol x!0" in line and "fact 2" in line and "fact 3" in line for line in changes)
    assert len(binary["preview_effects"]) == 4 and not binary["effects"]
    for case in [direct, var, binary, first, second]:
        assert not case["checked"] and case["solver"]
        assert case["query"] and "(assert " not in case["query"]
        check_copies(case)
    extra = example("twice").replace("sort A", "sort A\nconstant unused: A // unused")
    other, = inspect(extra)["cases"]
    for a, b in zip(direct["snapshots"], other["snapshots"], strict=True):
        for key in ["raw", "ordered", "compact"]:
            assert a[key] == b[key], key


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
    guided()
    generated_symbols()
    print("Copy checks passed for five guided cases and two generated-symbol cases")
