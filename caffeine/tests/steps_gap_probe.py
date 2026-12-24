"""Run black-box Steps verdict probes through the CLI or a batch adapter."""

from concurrent.futures import ThreadPoolExecutor
from itertools import islice
import json
from pathlib import Path
import subprocess
import tempfile


def classify(case, report):
    if report["checker"] != "steps":
        raise ValueError("Expected a Steps reply")
    if report["checked"]:
        return "+", ""
    error = report["error"]
    source = case["source"].encode()
    line = source.count(b"\n", 0, error["span"]["start"]) + 1
    letter = "-" if line == case["challenge_line"] else "E"
    return letter, f"Steps {report['status']}: {error['message']}"


def native(binary, cases):
    with tempfile.TemporaryDirectory(prefix="steps-gap-") as work:
        path = Path(work) / "trial.caf"
        for case in cases:
            path.write_text(case["source"], encoding="utf-8")
            result = subprocess.run([binary, "--cursor", "0", path], capture_output=True, timeout=20)
            if result.returncode not in (0, 1):
                raise RuntimeError(f"{binary} on {case['corpus']}:{case['line']}: {result.stderr!r}")
            reply = json.loads(result.stdout)
            if reply["checked"] != (result.returncode == 0):
                raise ValueError(f"Inconsistent CLI status on {case['corpus']}:{case['line']}")
            yield classify(case, reply)


def batch(binary, cases):
    sources = "".join(json.dumps(case["source"]) + "\n" for case in cases)
    result = subprocess.run([binary], input=sources, capture_output=True, text=True, timeout=120)
    if result.returncode:
        raise RuntimeError(f"{binary}: {result.stderr}")
    reports = map(json.loads, result.stdout.splitlines())
    for case, report in zip(cases, reports, strict=True):
        yield classify(case, report)


def chunks(source, size):
    iterator = iter(source)
    while group := tuple(islice(iterator, size)):
        yield group


def probe(binary, cases, *, jobs, use_batch=False):
    run = batch if use_batch else native
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for window in chunks(chunks(cases, 256), jobs * 2):
            for group in pool.map(lambda group: list(run(binary, group)), window):
                yield from group
