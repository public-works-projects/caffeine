"""Small propositional formulas for the Steps row-division comparison."""

from collections import deque

A, B, C, D, G, P, Q, R, S, T, U, V, W, X, Y, Z = "ABCDGPQRSTUVWXYZ"


def both(left, right):
    return ("and", left, right)


def either(left, right):
    return ("or", left, right)


def implies(left, right):
    return ("implies", left, right)


def iff(left, right):
    return ("iff", left, right)


def neg(body):
    return ("not", body)


def formula(tree, grouped=False):
    if isinstance(tree, str):
        return f"{tree}()"
    if tree[0] == "not":
        child = tree[1]
        text = formula(child, grouped)
        return f"not ({text})" if grouped or not isinstance(child, str) else f"not {text}"
    op, lhs, rhs = tree
    return f"({formula(lhs, grouped)} {op} {formula(rhs, grouped)})"


def top(tree, grouped=False):
    text = formula(tree, grouped)
    return text[1:-1] if not grouped and text.startswith("(") else text


def subtrees(tree):
    yield tree
    if not isinstance(tree, str):
        for child in tree[1:]:
            yield from subtrees(child)


def atoms(trees):
    return sorted({part for tree in trees for part in subtrees(tree) if isinstance(part, str)})


def cuts(tree, condition=False):
    if isinstance(tree, str):
        return
    if tree[0] == "not":
        for a, b in cuts(tree[1], not condition):
            yield neg(a), neg(b)
        return
    op, lhs, rhs = tree
    if op == ("or" if condition else "and"):
        yield lhs, rhs
    elif op == "iff":
        if condition:
            yield both(lhs, rhs), both(neg(lhs), neg(rhs))
        else:
            yield implies(lhs, rhs), implies(rhs, lhs)
    elif op != "implies" or not condition:
        for a, b in cuts(lhs, condition or op == "implies"):
            yield (op, a, rhs), (op, b, rhs)
        for a, b in cuts(rhs, condition):
            yield (op, lhs, a), (op, lhs, b)


def divisions(rows, depth_first=False):
    pending = deque([tuple(rows)])
    seen = set()
    take = pending.pop if depth_first else pending.popleft
    while pending:
        rows = take()
        if rows in seen:
            continue
        seen.add(rows)
        yield rows
        for i, tree in enumerate(rows):
            for pair in cuts(tree):
                pending.append(rows[:i] + pair + rows[i + 1:])


def joined(rows):
    tree, *rest = rows
    for row in rest:
        tree = both(tree, row)
    return (tree,)
