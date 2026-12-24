"""Regenerate the 97 hand programs and review sweep without stored verdicts."""

import itertools
from dataclasses import dataclass
from functools import cache, reduce
from operator import and_

from steps_wide_formula import (
    A, B, C, D, P, Q, R, S, U, V, W, X, Y, Z,
    atoms, both, divisions, either, iff, implies, joined, neg, subtrees, top,
)


@dataclass(frozen=True)
class Trial:
    prefix: str
    tail: str

    @property
    def source(self):
        return self.prefix + self.tail


@dataclass(frozen=True)
class Family:
    kind: str
    trials: tuple[Trial, ...]


def hand_cases():
    ab, xy = either(A, B), both(X, Y)
    for cite in [A, ab]:
        for goal in [X, xy]:
            yield f"grid {top(cite)} to {top(goal)}", [(implies(ab, xy), cite)], goal, cite
    yield "K1", [(implies(ab, both(X, W)), A)], X, A
    yield "K2", [(implies(ab, xy), ab), (both(implies(A, xy), implies(B, xy)), ab)], xy, ab
    yield "K3", [(implies(A, implies(S, xy)), A)], implies(S, xy), A
    yield "K4", [(implies(S, either(xy, Z)), S)], either(xy, Z), S
    deep = both(X, either(Y, both(U, V)))
    yield "K5", [(implies(S, deep), S)], deep, S
    yield "K6", [(iff(P, Q), neg(Q))], neg(P), iff(P, Q)
    yield "K7", [(implies(S, xy),)], implies(S, xy), implies(S, X)
    guarded = implies(both(S, W), xy)
    yield "K8", [(guarded, neg(xy), W)], neg(S), neg(xy)
    yield "K8-no-W", [(guarded, neg(xy))], neg(S), neg(xy)
    yield "K8-reverse", [(guarded, neg(xy), W)], neg(S), guarded
    guards = (implies(both(S, W), X), implies(both(S, V), Y), neg(xy), W, V)
    yield "different-guards", [guards], neg(S), neg(xy)
    yield "dual", [(implies(ab, R), A), (both(implies(A, R), implies(B, R)), A)], R, A
    for cite in [neg(X), neg(xy)]:
        yield top(cite), [(implies(S, xy), cite), (both(implies(S, X), implies(S, Y)), cite)], neg(S), cite
    yield "mp", [(implies(ab, R), ab)], R, ab
    yield "cn3", [(implies(S, xy), neg(xy))], neg(S), implies(S, xy)
    yield "identity", [(implies(ab, A), ab)], A, ab
    yield "ordinary-demand", [(implies(ab, R), A)], R, implies(ab, R)
    yield "duplicate", [(A,)], A, A
    yield "idle", [(D, A, implies(A, R))], R, D
    yield "chain", [(A, implies(A, B), implies(B, R))], R, A
    yield "conflict", [(D, neg(D))], R, D
    yield "missing-cell", [(implies(A, X), implies(B, X), implies(B, Y), ab)], xy, ab
    yield "two-inputs", [(both(X, Y), implies(xy, R))], R, xy


def header(book, goal, cite, grouped):
    predicates = "".join(f"predicate {a}()\n" for a in atoms([*book.values(), goal, cite]))
    specs = "".join(
        f"postulate spec {name}{'' if grouped else '()'} {{ {top(row, grouped)} }}\n"
        for name, row in book.items()
    )
    return f"{predicates}{specs}spec t {{ {top(goal, grouped)} }}\nproof t {{\n"


def trial(rows, names, goal, cite, prelude, grouped=False):
    working = "".join(f"  {top(row, grouped)} by {name}()\n" for row, name in zip(rows, names))
    tail = f"  {top(goal, grouped)} by {top(cite, grouped)}\n  close\n}}\n"
    return Trial(prelude + working, tail)


def hand():
    for kind, roots, goal, cite in hand_cases():
        forms = tuple(dict.fromkeys(v for root in roots for v in divisions(root, depth_first=True)))
        rows = dict.fromkeys(itertools.chain.from_iterable(forms))
        names = {row: f"r{i}" for i, row in enumerate(rows)}
        prelude = header({name: row for row, name in names.items()}, goal, cite, True)
        yield Family(kind, tuple(
            trial(rows, [names[row] for row in rows], goal, cite, prelude, True)
            for rows in forms
        ))


OPS = ("implies", "and", "or", "iff")
VALUATIONS = tuple(itertools.product((False, True), repeat=4))
UNIVERSE = (1 << len(VALUATIONS)) - 1
ATOMIC = {
    a: sum(1 << n for n, values in enumerate(VALUATIONS) if values[i])
    for i, a in enumerate("ABCD")
}


def shapes(leaves):
    if len(leaves) == 1:
        yield leaves[0]
        return
    for split in range(1, len(leaves)):
        for op in OPS:
            for left in shapes(leaves[:split]):
                for right in shapes(leaves[split:]):
                    yield (op, left, right)


def valid_condition(tree, condition=False):
    if isinstance(tree, str):
        return True
    op, left, right = tree
    if condition and op in ("implies", "iff"):
        return False
    return valid_condition(left, condition or op == "implies") and valid_condition(right, condition)


@cache
def models(tree):
    if isinstance(tree, str):
        return ATOMIC[tree]
    if tree[0] == "not":
        return UNIVERSE ^ models(tree[1])
    op, left, right = tree
    a, b = models(left), models(right)
    if op == "and":
        return a & b
    if op == "or":
        return a | b
    if op == "implies":
        return (UNIVERSE ^ a) | b
    return UNIVERSE ^ a ^ b


def satisfying(rows):
    return reduce(and_, map(models, rows), UNIVERSE)


def entails(mask, goal):
    return mask & (UNIVERSE ^ models(goal)) == 0


def extra_facts(root, pool):
    for count in range(3):
        for facts in itertools.combinations(pool, count):
            together = satisfying((root, *facts))
            if not together:
                continue
            omissions = tuple(
                satisfying((root, *facts[:i], *facts[i + 1:])) for i in range(count)
            )
            if not any(entails(m, fact) for m, fact in zip(omissions, facts)):
                yield facts, together, omissions


def challenges(root):
    pool = tuple(dict.fromkeys(
        expr for child in itertools.islice(subtrees(root), 1, None) for expr in (child, neg(child))
    ))
    for facts, current, omissions in extra_facts(root, pool):
        prior = satisfying(facts)
        compounds = (p for p in pool if p not in facts and not isinstance(p, str) and p[0] != "not")
        cites = (*facts, root, *compounds)
        for cite in cites:
            if not entails(current, cite):
                continue
            for goal in pool:
                if goal in facts or goal == cite or not entails(current, goal):
                    continue
                if not entails(prior, goal) and not any(entails(m, goal) for m in omissions):
                    yield facts, goal, cite


def sweep():
    for count in range(2, 5):
        for root in shapes("ABCD"[:count]):
            if not valid_condition(root):
                continue
            forms = tuple(divisions((root,)))
            if len(forms) == 1:
                continue
            forms += tuple(joined(rows) for rows in forms if len(rows) > 1)
            for facts, goal, cite in challenges(root):
                yield Family(root[0], tuple(written(rows, facts, goal, cite) for rows in forms))


def written(rows, facts, goal, cite):
    rows = (*rows, *facts)
    names = tuple(f"r{i}" for i in range(len(rows)))
    prelude = header(dict(zip(names, rows)), goal, cite, False)
    return trial(rows, names, goal, cite, prelude)
