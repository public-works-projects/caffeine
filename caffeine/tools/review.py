"""Measure Caffeine source files and parsed functions in physical lines."""

from dataclasses import dataclass
from pathlib import Path
import subprocess
import sys

import tree_sitter_bash
import tree_sitter_cpp
import tree_sitter_javascript
import tree_sitter_python
import tree_sitter_rust
from tree_sitter import Language, Parser


ROOT = Path(__file__).resolve().parents[2]
HOOKS = Path("src/smt/caffeine_hooks.h")
ARITHMETIC = Path("src/smt/caffeine_arithmetic.h")
PREPROCESS = Path("src/ast/caffeine_preprocess.h")
WORKFLOW = Path(".github/workflows/caffeine.yml")
GRAMMARS = {
    ".rs": tree_sitter_rust,
    ".js": tree_sitter_javascript,
    ".cpp": tree_sitter_cpp,
    ".h": tree_sitter_cpp,
    ".py": tree_sitter_python,
    ".sh": tree_sitter_bash,
}
FUNCTIONS = {
    "function_item", "function_definition", "closure_expression", "lambda_expression", "lambda",
    "function_declaration", "function_expression", "method_definition", "arrow_function",
    "generator_function_declaration", "generator_function",
}


@dataclass(frozen=True)
class Limits:
    target: int
    review: int
    maximum: int

    def classify(self, length):
        if length > self.maximum:
            return "error"
        if length >= self.review:
            return "review"
        if length > self.target:
            return "above target"
        return "ok"


SOURCE = Limits(300, 400, 600)
KERNEL = Limits(300, 300, 600)
FUNCTION = Limits(40, 60, 100)


HNF = Path("src/math/lp/caffeine_hnf.h")
HNF_CAPTURE = Path("src/math/lp/caffeine_hnf_capture.h")
EXTRA_SOURCES = (HOOKS, ARITHMETIC, PREPROCESS, HNF, HNF_CAPTURE, WORKFLOW)


def tracked():
    result = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "caffeine", *EXTRA_SOURCES], cwd=ROOT
    )
    paths = set(map(Path, result.decode().rstrip("\0").split("\0")))
    for expected in (*EXTRA_SOURCES, Path("caffeine/kernel/src/lib.rs")):
        if expected not in paths:
            raise ValueError(f"missing expected source {expected}")
    return sorted(p for p in paths if p.suffix != ".lock" and p.name != ".gitignore")


def functions(path, source):
    grammar = GRAMMARS.get(path.suffix)
    if grammar is None:
        return
    tree = Parser(Language(grammar.language())).parse(source)
    stack = [tree.root_node]
    while stack:
        node = stack.pop()
        start = node.start_point.row + 1
        if node.is_error or node.is_missing:
            raise ValueError(f"{path}:{start} cannot measure invalid {node.type} syntax")
        if node.is_named and node.type in FUNCTIONS:
            span = node.end_point.row - node.start_point.row + 1
            yield start, span
        stack.extend(reversed(node.children))


def measure(path, source):
    # sfnt headers distinguish bundled binary fonts from text and licenses.
    # A NUL or an unusual suffix alone must never exempt a source file.
    if (path.suffix.lower() in {".otf", ".ttf"} and b"\0" in source[:12]
            and source.startswith((b"OTTO", b"\x00\x01\x00\x00"))):
        return
    lines = source.count(b"\n") + int(bool(source) and not source.endswith(b"\n"))
    trusted = ("caffeine/kernel", "caffeine/limbs", "caffeine/ordered", "caffeine/rational")
    limits = KERNEL if any(path.is_relative_to(root) for root in trusted) else SOURCE
    yield limits, 1, lines
    for start, length in functions(path, source):
        yield FUNCTION, start, length


def check(paths):
    failed = False
    counts = {"file": 0, "function": 0}
    largest = dict.fromkeys(counts, 0)
    for path in paths:
        for limits, line, size in measure(path, (ROOT / path).read_bytes()):
            kind = "function" if limits == FUNCTION else "file"
            largest[kind] = max(largest[kind], size)
            counts[kind] += 1
            level = limits.classify(size)
            if level == "ok":
                continue
            msg = f"{kind} spans {size} lines ({level}, maximum {limits.maximum})"
            print(f"{path}:{line} {msg}")
            if level == "error":
                failed = True
    for kind, count in counts.items():
        print(f"Measured {count} {kind}s, longest {largest[kind]} lines")
    return int(failed)


if __name__ == "__main__":
    try:
        sys.exit(check(tracked()))
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
