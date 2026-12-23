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


def inspect(text, *options):
    result = subprocess.run(
        [CLI, "inspect", "-", "--stage", "json", *options],
        input=text, capture_output=True, text=True, timeout=30,
    )
    assert result.returncode == 0, (text, result.stderr)
    return json.loads(result.stdout)


def check_copies(case):
    captures = case["snapshots"]
    assert [s["name"] for s in captures] == ["Parsed", "Asserted", "Returned"]
    for snap in captures:
        assert "error" not in snap, snap
        assert "compact" not in snap and "compact_error" not in snap, snap
        source = snap["ordered"]
        reopened = inspect(source, "--rlimit", "5000")
        assert not reopened["checked"] and not reopened["proposal"], source
        page, = reopened["cases"]
        assert page["snapshots"], (source, page)
        parsed = page["snapshots"][0]
        assert "error" not in parsed, (source, parsed)
        assert json.loads(parsed["raw"]) == json.loads(snap["raw"]), (
            case["name"], snap["name"], source, parsed["ordered"]
        )


def example(name):
    return (EXAMPLES / (name + ".open.caf")).read_text()


def guided():
    twice = inspect(example("twice"))
    agreement = inspect(example("evalAgree"))
    adjunction = inspect(example("adjunction"))
    direct, = twice["cases"]
    var, num, binary = agreement["cases"]
    first, second = adjunction["cases"]
    assert agreement["proposal"] and not agreement["checked"]
    assert "use eval(VarRef(v), s)" in var["lines"]
    assert all(not line.startswith(("use eval_", "use free_")) for c in agreement["cases"] for line in c["lines"])
    assert [len(c["lines"]) for c in agreement["cases"]] == [4, 2, 8]
    assert [len(c["preview_effects"]) for c in agreement["cases"]] == [4, 2, 8]
    assert not second["checked"] and second["dependencies"] == ["unit"]
    assert "Requested · step(f(a))" in direct["observations"]
    assert not binary["unused_allows"] and binary["untranslatable_events"]
    assert "data AExp" in binary["query"]
    assert "(declare-datatypes" in binary["smt"]
    assert "(declare-sort AExp" not in binary["smt"]
    assert all("data AExp" in snap["ordered"] for snap in binary["snapshots"])
    automatic, = inspect(example("automatic"), "--rlimit", "3000")["cases"]
    assert automatic["solver"] == "Z3 could not decide"
    weighted, = inspect(example("arithmetic"))["cases"]
    parity, = inspect(example("parity"))["cases"]
    cut, = inspect(example("integer_cut"))["cases"]
    for case in [direct, var, num, binary, first, second, automatic, weighted, parity, cut]:
        assert not case["checked"] and case["solver"]
        answer = "unknown" if case is automatic else "unsat"
        assert case["solver_result"]["answer"] == answer
        assert len(case["event_kinds"]) == len(case["events"]) == len(case["observations"])
        assert case["query"] and "(assert " not in case["query"]
        preamble, _ = case["query"].split("spec {", 1)
        assert len(preamble.strip().splitlines()) == len(case["declaration_origins"])
        for event in case["untranslatable_events"] + case["unused_events"]:
            assert event["reason"] and event["message"].endswith(".")
            assert 0 <= event["index"] < len(case["events"])
        check_copies(case)
    extra = example("twice").replace("sort A", "sort A\nconstant unused: A // unused")
    other, = inspect(extra)["cases"]
    for a, b in zip(direct["snapshots"], other["snapshots"], strict=True):
        for key in ["raw", "ordered"]:
            assert a[key] == b[key], key


    return {
        "twice": {"Direct": direct},
        "arithmetic": {"Direct": weighted},
        "parity": {"Direct": parity},
        "integer_cut": {"Direct": cut},
        "evalAgree": {"VarRef": var, "Numeral": num, "Binary": binary},
        "automatic": {"Direct": automatic},
        "adjunction": {"unit": first, "alphaMonotone": second},
    }


def division_examples(name):
    # Before any suggestions a multi-spec run may stop at the first open proof.
    pages = {}
    for text in example(name).strip().split("\n\n"):
        label = text.split()[1].split("(")[0]
        page, = inspect(text)["cases"]
        assert page["solver_result"]["answer"] == "unsat", page
        assert not page["checked"] and "(mod " in page["smt"]
        check_copies(page)
        pages[label] = page
    if name == "conventions":
        assert set(pages) == {"signs", "floorRange"}
        assert "(ite " in pages["floorRange"]["smt"]
        return pages
    assert set(pages) == {"recompose", "signedPair", "range", "sumBound"}
    assert "(div n -5)" in pages["recompose"]["smt"]
    assert "(div -17 -5)" in pages["signedPair"]["smt"]
    return pages


def real_zero():
    for divisor in ["0.0", "d"]:
        for rhs, answer in [("0.0", "unsat"), ("1.0", "sat")]:
            reply = inspect(f"""spec zero(x: Real, d: Real) {{
    z: d = 0.0
    show divReal(x, {divisor}) = {rhs}
}}
proof zero {{ close }}""")
            page, = reply["cases"]
            assert not reply["checked"]
            assert page["solver_result"]["answer"] == answer, page
            if answer == "sat":
                assert not reply["proposal"]
            assert ("(ite (= d 0.0) 0.0 (/ x d))" in page["smt"]) == (divisor == "d")
            check_copies(page)


def fixed_zero():
    for op, value, wrong in [
        ("divEuclid", "0", "n"), ("remEuclid", "n", "0"),
        ("divTrunc", "0", "n"), ("remTrunc", "n", "0"),
        ("divFloor", "0", "n"), ("modFloor", "n", "0"),
    ]:
        for divisor in ["0", "d"]:
            for rhs, answer in [(value, "unsat"), (wrong, "sat")]:
                reply = inspect(f"""spec zero(n: Int, d: Int) {{
    z: d = 0
    show {op}(n, {divisor}) = {rhs}
}}
proof zero {{ close }}""")
                page, = reply["cases"]
                assert page["solver_result"]["answer"] == answer, page
                assert not reply["checked"]
                if answer == "sat":
                    assert not reply["proposal"]
                assert ("(ite (= d 0)" in page["smt"]) == (divisor == "d")
                check_copies(page)


def division_names_and_zero():
    declarations = "function div(Int, Int) -> Int\nfunction mod(Int, Int) -> Int\n"
    controls = [
        (declarations, "(n: Int) { div(n, 2) = divEuclid(n, 2) or mod(n, 2) = remEuclid(n, 2) }"),
        ("", "(div: Int, mod: Int) { remEuclid(div, mod) = 2 }"),
        ("", " { remEuclid(7, 0) = 0 or divEuclid(7, 0) = 7 }"),
    ]
    for prefix, body in controls:
        reply = inspect(f"{prefix}spec test{body}\nproof test {{ close }}")
        page, = reply["cases"]
        assert page["solver_result"]["answer"] == "sat", page
        assert not reply["proposal"] and not reply["checked"]
        check_copies(page)
        if prefix:
            parsed = page["snapshots"][0]["ordered"]
            for op, call in [("div", "divEuclid"), ("mod", "remEuclid")]:
                assert f"($caffeine.user.{op} n 2)" in page["smt"]
                assert f"{op}(n, 2) = {call}(n, 2)" in parsed
    bound, = inspect("""spec test {
    native: forall div: Int. remEuclid(div, 3) = divEuclid(div, 2)
    show false
}
proof test { close }""")["cases"]
    assert "spec native(div: Int)" in bound["snapshots"][0]["ordered"]
    check_copies(bound)


def preprocessing_examples(runs):
    root = EXAMPLES / "preprocessing"
    expected = {}
    for name, cases in runs.items():
        directory = root / name
        source = EXAMPLES / (name + ".open.caf")
        options = ["--rlimit", "3000"] if name == "automatic" else []
        trace = subprocess.check_output(
            [CLI, "inspect", source, "--stage", "preprocessing", *options], timeout=30
        )
        if name == "evalAgree":
            starts = [trace.index(f"{name} / {label}\n".encode()) for label in cases]
            assert starts[0] == 0 and starts == sorted(starts)
            for label, start, stop in zip(cases, starts, starts[1:] + [len(trace)], strict=True):
                expected[directory / label / "trace.txt"] = trace[start:stop]
        else:
            expected[directory / "trace.txt"] = trace
        for label, case in cases.items():
            for index, snap in enumerate(case["snapshots"]):
                stage = snap["name"].lower()
                path = directory / label / f"{index}-{stage}-ordered.caf"
                expected[path] = snap["ordered"].encode()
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
    arith, = inspect("""spec t(n: Int, k: Int) {
    h: n < k
    g: n + 1 >= k
    show false
}
proof t {
    close
}""")["cases"]
    skolem, = inspect("""sort A
predicate R(A, A)
spec t(a: A) {
    h: forall x: A. exists y: A. R(x, y)
    show false
}
proof t {
    close
}""")["cases"]
    check_copies(arith)
    check_copies(skolem)
    assert "*" in arith["snapshots"][1]["ordered"]
    assert "function y!0(A) -> A" in skolem["snapshots"][2]["ordered"]


if __name__ == "__main__":
    squares, = inspect(example("real_square"))["cases"]
    assert squares["solver_result"]["answer"] == "unsat"
    assert squares["arithmetic_origin"]["kind"] == "source"
    check_copies(squares)
    repeating, = inspect(example("real_square").replace("divReal(1.0, 4.0)", "divReal(1.0, 3.0)"))["cases"]
    folded = repeating["snapshots"][1]["ordered"]
    assert "divReal(1.0, 3.0)" in folded
    reopened, = inspect(folded)["cases"]
    assert "divReal(1.0, 3.0)" in reopened["snapshots"][0]["ordered"]
    assert any("changes the Parsed term shape" in w for w in reopened["warnings"])
    cut, = inspect(example("mixed_cut"))["cases"]
    assert cut["solver_result"]["answer"] == "unsat"
    assert cut["arithmetic_origin"]["kind"] == "source"
    check_copies(cut)
    mixed, = inspect(example("mixed"))["cases"]
    assert mixed["solver_result"]["answer"] == "unsat"
    assert "(to_real n)" in mixed["smt"]
    assert any("toReal(n)" in line for line in mixed["observations"])
    assert "to_real" in str(mixed["events"])
    check_copies(mixed)
    signed, = inspect(example("signed_divisor"))["cases"]
    assert signed["solver_result"]["answer"] == "unsat"
    check_copies(signed)
    positive, = inspect(example("real"))["cases"]
    assert positive["solver_result"]["answer"] == "unsat"
    assert " Real)" in positive["smt"] and " 1.0)" in positive["smt"]
    origin = positive["arithmetic_origin"]
    assert origin["kind"] == "solver"
    step, = [e["data"] for e in positive["typed_events"] if e["index"] == origin["event"]]
    assert step["kind"] == "linear_conflict"
    assert [(r["assertion"], r["coefficient"], r["negated"], r.get("binding"))
            for r in step["rows"]] == [
        (0, "1/2", False, None),
        (2, "1", False, "normalized"),
        (1, "1/2", True, "normalized"),
    ]
    check_copies(positive)
    weak, = inspect(example("real").replace("x - y >", "x - y >="))["cases"]
    assert weak["solver_result"]["answer"] == "sat"
    check_copies(weak)
    watched, = inspect(example("derived_bound"))["cases"]
    assert watched["solver_result"]["answer"] == "sat"
    check_copies(watched)
    # The authored bvmul is unconstrained, even on zero.
    shadow, = inspect("""function bvmul(Word[8], Word[8]) -> Word[8]
spec alias(a: Word[8]) { bvmul(a, word(8, 0)) = word(8, 0) }
proof alias { close }""")["cases"]
    assert "$caffeine.user.bvmul" in shadow["smt"]
    assert shadow["solver_result"]["answer"] == "sat"
    check_copies(shadow)
    word, = inspect(example("word"))["cases"]
    assert word["solver_result"]["answer"] == "unsat"
    assert "(_ BitVec 8)" in word["smt"] and "(bvsub (bvadd " in word["smt"]
    assert word["arithmetic_origin"]["kind"] == "source"
    check_copies(word)
    sign = {c["name"]: c for c in inspect(example("sign"))["cases"]}
    assert list(sign) == ["Greater", "Equal", "Less"]
    for tag, page in sign.items():
        assert page["solver_result"]["answer"] == "unsat"
        assert page["smt"].count(":qid compare_eq") == 1
        assert f"Constructor · {tag}" in page["origins"]
        check_copies(page)
    for tag, answer in [("Less", "unsat"), ("Greater", "sat")]:
        statement = f"spec c {{ forall a: Int, b: Int. compare(a, b) = {tag} implies a < b }}\nproof c {{ close }}"
        probe, = inspect(statement)["cases"]
        assert probe["solver_result"]["answer"] == answer, probe
        check_copies(probe)
    preprocessing_examples({
        **guided(),
        "real": {"Direct": positive},
        "mixed": {"Direct": mixed},
        "mixed_cut": {"Direct": cut},
        "real_square": {"Direct": squares},
        "word": {"Direct": word},
        "sign": sign,
        "derived_bound": {"Direct": watched},
        "euclidean": division_examples("euclidean"),
        "signed_divisor": {"Direct": signed},
        "conventions": division_examples("conventions"),
    })
    real_zero()
    fixed_zero()
    division_names_and_zero()
    generated_symbols()
    print("Copy checks passed for twenty-six example queries, two comparison links and a weakened bound, a shadowed word operator, 32 division controls and two generated-symbol cases")
