"""Freeze the independently generated Wide Gap corpus for repeatable testing.

The research directory supplies the six original JSONLs and the published
research renderer in real.py/core.py. Normal runs read the exact selected
sources from the compressed fixture in this repository.
"""

import argparse
import base64
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
from random import Random
import sys

from steps_gap_probe import probe


CORPORA = ("g1", "g2", "g3", "g3d", "g3f", "g4")
BASE_COUNTS = (1131, 0, 4133, 3429, 3672, 689)
SAMPLE_PER_STATUS = 128


def selected_lines(path, previous):
    sample = {"accepted": [], "other": []}
    seen = Counter()
    rng = Random(731)
    candidates = []
    with path.open(encoding="utf-8") as source:
        for number, line in enumerate(source, 1):
            record = json.loads(line)
            accepted = record["today"] == "+"
            signature = "accepted" if accepted else "other"
            if accepted and (previous is None or previous[number - 1][:1] != "+"):
                candidates.append((number, record))
                continue
            seen[signature] += 1
            retain(sample[signature], (number, record), seen[signature], rng)
    return candidates, sorted(sample["accepted"] + sample["other"])


def retain(bucket, entry, seen, rng):
    if len(bucket) < SAMPLE_PER_STATUS:
        bucket.append(entry)
    elif (slot := rng.randrange(seen)) < SAMPLE_PER_STATUS:
        bucket[slot] = entry


def render(corpus, entries, core, real):
    for number, record in entries:
        rows = [core.parse(x) for x in record["rows"]]
        assumptions = [core.parse(x) for x in record["assume"]]
        goal, cite = core.parse(record["g"]), core.parse(record["d"])
        source, challenge_line = real.source(rows, goal, cite, assumptions)
        yield {
            "corpus": corpus, "line": number, "source": source, "challenge_line": challenge_line,
            "old": record["today"], "kind": "unclassified",
        }, (rows, assumptions, goal, cite)


def has_constant(core, form):
    if not isinstance(form, tuple):
        return False
    return (
        core.entails([], form)
        or core.entails([], ("not", form))
        or any(has_constant(core, part) for part in form[1:])
    )


def classify_lost(case, logical_rows, result, core):
    letter, message = result
    if letter == "+":
        return None
    rows, hypotheses, goal, cite = logical_rows
    if any(has_constant(core, f) for f in [*rows, *hypotheses, goal, cite]):
        kind = "constant-part"
    else:
        # The research run classified the first 160 characters. Retain that
        # grouping for comparison and preserve the full message in the fixture.
        kind = "citation" if "plays no part" in message[:160] else "other-loss"
    return {**case, "kind": kind, "base": letter, "base_message": message}


def corpus(args, name, core, real):
    path = args.research / "data" / f"{name}.jsonl"
    verdicts = path.with_name(f"a353_{name}.verdicts")
    previous = verdicts.read_text().splitlines() if verdicts.exists() else None
    chosen, sample = selected_lines(path, previous)
    inputs = list(render(name, chosen, core, real))
    results = probe(args.base, (case for case, _ in inputs), jobs=args.jobs, use_batch=args.batch)
    losses = []
    survivors = []
    seen = 0
    rng = Random(731)
    for (case, logical_rows), result in zip(inputs, results, strict=True):
        loss = classify_lost(case, logical_rows, result, core)
        if loss is not None:
            losses.append(loss)
        elif previous is None:
            # g3f/g4 selected all old successes, so sample their survivors here.
            seen += 1
            retain(survivors, (case, logical_rows), seen, rng)
    chosen_samples = sorted([*render(name, sample, core, real), *survivors], key=lambda item: item[0]["line"])
    samples = [
        {**case, "kind": "sample", "entails": core.entails(rows + hypotheses, goal)}
        for case, (rows, hypotheses, goal, _) in chosen_samples
    ]
    return losses, samples


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def run(args, core, real):
    frozen = []
    for name, expected in zip(CORPORA, BASE_COUNTS, strict=True):
        losses, samples = corpus(args, name, core, real)
        print(name, len(losses), dict(Counter(case["kind"] for case in losses)), flush=True)
        if len(losses) != expected:
            raise ValueError(f"{name} expected {expected} be29bf9aa losses, got {len(losses)}")
        with args.losses.open("a", encoding="utf-8") as out:
            for case in losses:
                print(json.dumps(case, separators=(",", ":")), file=out)
        frozen.extend(losses + samples)
    fingerprints = dict()
    for file in ("gen.py", "spell.py", "core.py", "real.py", *(f"data/{n}.jsonl" for n in CORPORA)):
        fingerprints[file] = digest(args.research / file)
    for name in CORPORA[:4]:
        file = f"data/a353_{name}.verdicts"
        fingerprints[file] = digest(args.research / file)
    header = {"format": 1, "old": "3ac305360", "base": "be29bf9aa", "inputs_sha256": fingerprints,
              "sample_per_status": SAMPLE_PER_STATUS, "sample_seed_per_corpus": 731,
              "scope": "a353 losses for g1,g2,g3,g3d and all 3ac accepts for g3f,g4"}
    output = "\n".join(json.dumps(record, separators=(",", ":")) for record in [header, *frozen]) + "\n"
    save(args.output, output.encode())


def save(path, raw):
    data = gzip.compress(raw, mtime=0)
    if path.suffix == ".b85":
        # Generated artifact. Text wrapping gives its compressed bytes stable
        # line boundaries for Git and the repository's source size scanner.
        data = base64.b85encode(data)
        data = b"\n".join(data[i:i + 4000] for i in range(0, len(data), 4000)) + b"\n"
    path.write_bytes(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("research", type=Path)
    parser.add_argument("base", type=Path)
    parser.add_argument("output", type=Path, help="destination with .b85 or .gz suffix")
    parser.add_argument("losses", type=Path, help="plain JSONL for fast iteration")
    parser.add_argument("--batch", action="store_true")
    parser.add_argument("--jobs", type=int, default=12)
    args = parser.parse_args()
    args.base = args.base.resolve(strict=True)
    sys.path.insert(0, str(args.research.resolve(strict=True)))
    import core
    import real
    args.losses.write_bytes(b"")
    run(args, core, real)


if __name__ == "__main__":
    main()
