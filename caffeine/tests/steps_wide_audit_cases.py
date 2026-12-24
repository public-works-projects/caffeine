"""Authored Steps spelling controls for the builtin and exhaustiveness decisions."""

from dataclasses import dataclass, replace


@dataclass(frozen=True)
class Case:
    family: str
    spelling: str
    source: str
    previous: str
    candidate: str
    reading: str | None = None
    notice: str | None = None
    builtin: bool = False
    single_row: bool = False
    no_warning: bool = False
    discharged: int | None = None
    cited: tuple[int, ...] | None = None


def program(goal, rows, lines, *, symbols="A B C D F J P Q R S X"):
    declarations = [f"predicate {name}()" for name in symbols.split()]
    book = [f"postulate spec r{i} {{ {form} }}" for i, form in enumerate(rows)]
    prefix = [f"{form} by r{i}()" for i, form in enumerate(rows)]
    proof = [f"    {line}" for line in (*prefix, *lines)]
    return "\n".join([*declarations, *book, f"spec t {{ {goal} }}", "proof t {", *proof, "    close", "}", ""])


def excluded_middle():
    arms = ("A() implies C()", "not A() implies C()")
    let_open = "C() by lem(A())"
    yield Case("lem", "lemst", program("C()", arms, (let_open,)),
               "open", "checked", "wide", builtin=True, single_row=True)
    yield Case("lem", "lemor", program("C()", arms, (
        "A() or not A() by lem(A())", "C() by A() or not A()",
    )), "checked", "checked", "wide")
    for given in [(), ("A() or not A() by lem(A())",)]:
        name = "cover-prior-split" if given else "lemas"
        source = program("C()", arms, (*given, "assume A()", "assume not A()", let_open))
        yield Case("lem", name, source, "checked", "checked", "cover", builtin=True)
    opposing = ("B() implies X()", "B() implies not X()")
    sym = program("not B()", opposing, ("not B() by lem(X())",))
    yield Case("lem", "sym3", sym, "open", "checked", "wide", builtin=True, single_row=True)
    raw = program("not B()", opposing, ("not B() by X() or not X()",))
    yield Case("lem", "sym3-raw-excluded-middle", raw, "open", "checked", single_row=True)
    idle = program("R()", ("R()",), ("R() by lem(A())",))
    yield Case("lem", "unrelated-pivot", idle, "open", "open")
    raw_idle = program("R()", ("R()",), ("R() by A() or not A()",))
    yield Case("lem", "unrelated-exhaustive-citation", raw_idle, "open", "open")
    vacuous = program("(A() implies R()) and (not A() implies R())", ("R()",), (
        "assume A()", "assume not A()", "R() by lem(A())",
    ))
    yield Case("lem", "vacuous-cover", vacuous, "checked", "checked", "cover",
               "vacuous_cover", builtin=True)


def compound_lem():
    pivot = "A() and B()"
    arms = (f"{pivot} implies C()", f"not ({pivot}) implies C()")
    split = f"({pivot}) or not ({pivot})"
    direct = program("C()", arms, (f"C() by lem({pivot})",))
    yield Case("compound-lem", "builtin", direct, "open", "checked", "cover", builtin=True, discharged=0)
    written = program("C()", arms, (f"{split} by lem({pivot})", f"C() by {split}"))
    yield Case("compound-lem", "written", written, "open", "checked", "cover", discharged=0)


def opened_and_stated():
    rows = ("A() or B()", "A() implies J()", "B() implies R()")
    cite = "R() by A() or B()"
    for spelling, opening, previous, reading, discharged in [
        ("mixed-ephemeral", ("assume A()", "R() by left()"), "open", "cover", 1),
        ("mixed-written", ("assume A()", "A() implies R() by left()"), "checked", "wide", 0),
        ("mixed-real-cover", ("assume A()", "R() by left()", "assume B()"), "checked", "cover", 2),
    ]:
        src = program("R()", rows, (*opening, cite))
        src = src.replace("spec t {", "postulate spec left { A() implies R() }\nspec t {")
        yield Case("opened-and-stated", spelling, src, previous, "checked", reading, discharged=discharged)
    one_unused = program("R()", ("R()", "A() or B()", "A() implies J()", "B() implies J()"), (
        "assume A()", "R() by left()", "assume B()", cite,
    )).replace("spec t {", "postulate spec left { A() implies R() }\nspec t {")
    yield Case("opened-and-stated", "one-unused", one_unused, "checked", "checked", "cover", no_warning=True)


def exhaustive():
    cases = ("A()", "(not A() and B())", "(not A() and not B())")
    rows = tuple(f"{arm} implies C()" for arm in cases)
    implicit = program("C()", rows, ("C() by " + " or ".join(cases),))
    yield Case("exhaustiveness", "ren4line", implicit, "open", "checked", "cover", single_row=True, discharged=0)
    missing = program("C()", rows, ("C() by " + " or ".join(cases[:-1]),))
    yield Case("exhaustiveness", "incomplete-citation", missing, "open", "open")
    grouped = ("A() or B()", "C() or D()", "((A() or B()) and (C() or D())) implies F()")
    yield Case("product", "grouped", program("F()", grouped, ("F() by A() or B()",)),
               "checked", "checked")
    terms = ("(A() and C())", "(A() and D())", "(B() and C())", "(B() and D())")
    pairs = (*grouped[:2], *(f"{term} implies F()" for term in terms))
    yield Case("product", "implicit-pairs", program("F()", pairs, ("F() by A() or B()",)),
               "open", "open")
    product = "F() by " + " or ".join(terms)
    yield Case("product", "written-product", program("F()", pairs, (product,)),
               "open", "checked", "cover", single_row=True, discharged=0)
    yield Case("product", "missing-support", program("F()", pairs[1:], (product,)), "open", "open")
    square = tuple(f"({a} and {b}) implies F()" for a in ("A()", "not A()") for b in ("B()", "not B()"))
    yield Case("product", "implicit-square", program("F()", square, (f"F() by {square[0]}",)),
               "open", "open")


def retained():
    clash = program("false", ("X()", "not X()"), ("false by lnc(X())",))
    yield Case("lnc", "false", clash, "checked", "checked", "clash")
    non_false = program("not B()", ("B() implies X()", "B() implies not X()"), ("not B() by lnc(X())",))
    yield Case("lnc", "not-a-false-line", non_false, "invalid", "invalid")
    refl = """sort T
spec t(x: T) { x = x }
proof t {
    x = x by refl
    close
}
"""
    yield Case("equality", "refl", refl, "checked", "checked", "reflexivity")
    yield Case("equality", "refl-call", refl.replace("by refl", "by refl()"), "invalid", "invalid")
    subst = """sort T
predicate P(T)
postulate spec equal(x: T, y: T) { x = y }
postulate spec seed(x: T) { P(x) }
spec t(x: T, y: T) { P(y) }
proof t {
    x = y by equal(x, y)
    P(x) by seed(x)
    P(y) by x = y
    close
}
"""
    yield Case("equality", "substitution", subst, "checked", "checked", "substitution")
    equiv = ("(P() and Q()) iff S()", "(P() and Q()) and R()")
    line = "S() and R() by (P() and Q()) iff S()"
    yield Case("iff", "exact-replacement", program("S() and R()", equiv, (line,)),
               "checked", "checked", "equivalence")
    yield Case("iff", "regrouped-wide", program("S() and R()", (equiv[0], "P() and (Q() and R())"), (line,)),
               "checked", "checked", "wide")


def discharged():
    implication = "A() implies C()"
    prefix = ("assume A()", "C() by seed()")
    source = program(implication, (), (*prefix, f"{implication} by {implication}"))
    source = source.replace("spec t {", "postulate spec seed { C() }\nspec t {")
    yield Case("discharge", "implication-from-child", source, "checked", "checked", "wide")
    stated = source.replace("    assume A()", f"    {implication} by given()\n    assume A()")
    stated = stated.replace("spec t {", f"postulate spec given {{ {implication} }}\nspec t {{")
    yield Case("discharge", "implication-also-stated", stated, "checked", "checked", "wide")

    rows = ("A() implies X()", "A() implies not X()")
    body = ("assume A()", "false by lnc(X())", "not A() by A() implies false")
    yield Case("discharge", "negation-from-child", program("not A()", rows, body), "checked", "checked", "wide")
    yield Case("discharge", "negation-also-stated",
               program("not A()", (*rows, "A() implies false"), body), "checked", "checked", "wide")


def cases():
    yield from excluded_middle()
    yield from compound_lem()
    yield from opened_and_stated()
    yield from exhaustive()
    yield from retained()
    yield from discharged()


def alias_profile(case):
    """Keep the old baseline while checking the audit after alias unification."""
    if case.family == "lnc":
        return replace(case, candidate="checked", reading="wide", cited=())
    if (case.family, case.spelling) == ("lem", "cover-prior-split"):
        return replace(case, builtin=False, cited=(2,))
    return case
