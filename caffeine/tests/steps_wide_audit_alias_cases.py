"""Spelling families for the Steps lem and lnc aliases."""

from dataclasses import dataclass

from steps_wide_audit_cases import Case, program


SPELLINGS = ("lem", "excluded-middle", "lnc", "noncontradiction")


def reasons(pivot):
    return (
        f"lem({pivot})",
        f"{pivot} or not {pivot}",
        f"lnc({pivot})",
        f"not ({pivot} and not {pivot})",
    )


@dataclass(frozen=True)
class Family:
    name: str
    goal: str
    rows: tuple[str, ...]
    pivot: str
    seeded: bool
    previous: tuple[str, ...]
    expected: str = "checked"
    reading: str | None = None

    def variants(self):
        for name, reason, old in zip(SPELLINGS, reasons(self.pivot), self.previous, strict=True):
            prefix = (f"{reasons(self.pivot)[1]} by lem({self.pivot})",) if self.seeded else ()
            yield Case(self.name, name, program(self.goal, self.rows, (*prefix, f"{self.goal} by {reason}")),
                       old, self.expected)


CHECKED = "checked"
OPEN = "open"
INVALID = "invalid"


def claims(pivot):
    return (
        ("not-B", "not B()", (f"B() implies {pivot}", f"B() implies not {pivot}")),
        ("common-result", "C()", (f"{pivot} implies C()", f"not {pivot} implies C()")),
        ("false", "false", (pivot, f"not {pivot}")),
        ("excluded-middle", reasons(pivot)[1], ()),
        ("noncontradiction", reasons(pivot)[3], ()),
    )


def families():
    # Statuses in the order lem, excluded middle, lnc, noncontradiction.
    ordinary = (CHECKED, CHECKED, INVALID, OPEN)
    false_line = (CHECKED, CHECKED, CHECKED, OPEN)
    unstated_identity = (CHECKED, OPEN, INVALID, OPEN)
    stated = (CHECKED, CHECKED, INVALID, CHECKED)
    previous = {
        ("atomic", False): (ordinary, ordinary, false_line, unstated_identity, unstated_identity),
        ("compound", False): (ordinary, ordinary, false_line, unstated_identity, unstated_identity),
        ("atomic", True): (stated, stated, (CHECKED,) * 4, stated, stated),
        ("compound", True): (ordinary, ordinary, false_line, stated, stated),
    }
    for label, pivot in (("atomic", "X()"), ("compound", "(P() and Q())")):
        for seeded in (False, True):
            location = "earlier-row" if seeded else "no-row"
            old = previous[label, seeded]
            for (name, goal, rows), statuses in zip(claims(pivot), old, strict=True):
                reading = "wide"
                if name == "common-result":
                    reading = None
                elif label == "compound" and name in {"not-B", "false"}:
                    reading = "cover"
                yield Family(f"{label}/{location}/{name}", goal, rows, pivot, seeded, statuses, reading=reading)
        yield Family(f"{label}/unrelated", "R()", ("R()",), pivot, False,
                     (OPEN, OPEN, INVALID, OPEN), OPEN)


def incomplete():
    for name, pivot in [("atomic", "A()"), ("compound", "(P() and Q())")]:
        other = f"(not {pivot} and B())"
        source = program("C()", (f"{pivot} implies C()", f"{other} implies C()"),
                         (f"C() by {pivot} or {other}",))
        yield Case(f"{name}/nonexhaustive", "incomplete-citation", source, OPEN, OPEN)
