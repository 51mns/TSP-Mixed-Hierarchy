#!/usr/bin/env python3
"""Extract the frozen Lean K5 table without evaluating Lean or using dependencies."""

import argparse
import hashlib
import json
import re
from pathlib import Path


def extract(source: Path) -> dict:
    raw = source.read_bytes()
    text = raw.decode()
    pattern = re.compile(
        r"\{ root := (\d+), labels := \[([\d, ]+)\], denominator := (\d+), terms := \[(.*?)\n  \] \}",
        re.S,
    )
    entries: list[dict] = []
    for root, labels, denominator, body in pattern.findall(text):
        terms = [
            [list(map(int, mult.split(","))), int(weight)]
            for mult, weight in re.findall(
                r"\{ multiplicities := \[([\d, ]+)\], weight := (\d+) \}", body
            )
        ]
        entries.append(
            dict(
                root=int(root),
                labels=list(map(int, labels.split(","))),
                denominator=int(denominator),
                terms=terms,
            )
        )
    keys = {(e["root"], tuple(e["labels"])) for e in entries}
    if len(entries) != 243 or len(keys) != 243:
        raise ValueError("Expected exactly 243 distinct certificate keys")
    return {
        "source": "K5Data.lean",
        "source_sha256": hashlib.sha256(raw).hexdigest(),
        "certificates": entries,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(json.dumps(extract(args.source), indent=2) + "\n")
