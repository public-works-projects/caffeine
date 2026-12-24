"""Owner's three reported examples and refusal boundaries."""

from steps_wide_audit_cases import program


AB = "A() or B()"
CD = "C() or D()"
FINAL = "F() by A() or B()"
FLAT = (
    AB, CD, "(A() and C()) implies F()", "(A() and D()) implies F()",
    "(B() and C()) implies F()", "(B() and D()) implies F()",
)
SQUARE = (
    "(A() and B()) implies F()", "(A() and not B()) implies F()",
    "(not A() and B()) implies F()", "(not A() and not B()) implies F()",
)


def control(name, rows, goal, final, old, expected):
    source = program(goal, rows, (final,))
    return {
        "corpus": name, "line": 1, "kind": "control", "source": source,
        "challenge_line": len(source.splitlines()) - 2,
        "old": old, "expected": expected,
    }


def controls():
    nested = f"({AB}) implies (({CD}) implies F())"
    agrees = "A() iff B()"
    nested_iff = f"({AB}) implies (({agrees}) implies F())"
    one_cut = (AB, CD, f"(A() and ({CD})) implies F()", f"(B() and ({CD})) implies F()")
    yield control("u_nested", (AB, CD, nested), "F()", FINAL, "+", "+")
    yield control("u_iff", (AB, agrees, nested_iff), "F()", FINAL, "+", "+")
    yield control("u_onecut", one_cut, "F()", FINAL, "-", "+")
    grouped = (AB, CD, f"(({AB}) and ({CD})) implies F()")
    yield control("u_grouped", grouped, "F()", FINAL, "+", "+")
    yield control("or-introduction", ("B()",), "not B() or B()", "not B() or B() by B()", "+", "+")
    yield control("implicit-pairs", FLAT, "F()", FINAL, "-", "-")
    yield control("implicit-square", SQUARE, "F()", f"F() by {SQUARE[0]}", "-", "-")
    unrelated = ("D()", "A()", "A() implies R()")
    yield control("idle-citation", unrelated, "R()", "R() by D()", "-", "-")
