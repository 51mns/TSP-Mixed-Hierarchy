"""Replay the paper and compare the results with the frozen JSON files."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from tools.extract_k5 import extract

ROOT = Path(__file__).resolve().parents[1]
PYTHON = (sys.executable, "-B", "-E", "-s", "-S")


def require(ok: bool, why: str) -> None:
    if not ok:
        raise RuntimeError(why)


def checked(command: list[str], data: bytes = b"") -> bytes:
    return subprocess.run(command, cwd=ROOT, check=True, input=data, stdout=subprocess.PIPE).stdout


def python(*args: str) -> bytes:
    return checked([*PYTHON, *args])


def compare_json(expected: str, actual: bytes) -> None:
    require(json.loads(actual) == json.loads((ROOT / expected).read_bytes()), f"Mismatch in {expected}")
    print(f"PASS {expected}", flush=True)


def checksums() -> None:
    rows = (ROOT / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines()
    checked_files = set()
    for row in rows:
        digest, name = row.split("  ", 1)
        path = (ROOT / name).resolve()
        require(path.is_relative_to(ROOT) and name not in checked_files, f"Unexpected path {name}")
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"Hash mismatch in {name}")
        checked_files.add(name)
    manifest = json.loads((ROOT / "PACKAGE-MANIFEST.json").read_bytes())
    files = manifest["files"]
    require(len(files) + 1 == len(checked_files), "Manifest length mismatch")
    require(
        {entry["path"] for entry in files} | {"PACKAGE-MANIFEST.json"} == checked_files,
        "Manifest file set mismatch",
    )
    for entry in files:
        blob = (ROOT / entry["path"]).read_bytes()
        require(
            len(blob) == entry["bytes"] and hashlib.sha256(blob).hexdigest() == entry["sha256"],
            f"Manifest mismatch in {entry['path']}",
        )
    print(f"PASS {len(rows)} SHA-256 entries and JSON manifest", flush=True)


def table() -> None:
    data = extract(ROOT / "K5Data.lean")
    require(data == json.loads((ROOT / "mixed_tsp/data/k5.json").read_bytes()), "K5 JSON differs")
    entries = data["certificates"]
    rows = []
    for entry in entries:
        key = "".join(map(str, [entry["root"], *entry["labels"]]))
        terms = ["".join(map(str, digits)) + "*" + str(w) for digits, w in entry["terms"]]
        rows.append(" ".join([key, str(entry["denominator"]), *terms]))
    text = (ROOT / "paper/k5.txt").read_text(encoding="utf-8").splitlines()
    require(sorted(rows) == sorted(text), "K5 text differs")
    require(sum(len(e["terms"]) for e in entries) == 2148, "Unexpected K5 term count")
    require({e["denominator"] for e in entries} == {6, 12}, "Unexpected K5 denominators")
    print(python("paper/check_k5.py").decode().strip(), flush=True)
    print("PASS Lean, JSON and text tables agree", flush=True)


def cpp() -> None:
    compiler = os.environ.get("CXX", "c++")
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp) / "cuts")
        checked([compiler, "-std=c++20", "-O2", "witness/direct_cut_check.cpp", "-o", exe])
        data = (ROOT / "witness/instance.txt").read_bytes()
        out = checked([exe], data)
        require(out == (ROOT / "witness/direct_cut_check.log").read_bytes(), "C++ cut list differs")
        print("PASS C++", out.decode().splitlines()[0], flush=True)


def computations() -> None:
    table()
    require(
        (ROOT / "paper/instance.txt").read_bytes() == (ROOT / "witness/instance.txt").read_bytes(),
        "Witness inputs differ",
    )
    compare_json("witness/instance.json", python("witness/verify_separation.py"))
    compare_json("paper/tour.json", python("paper/support_dp.py"))
    print(python("paper/test_dp.py").decode().strip(), flush=True)
    witness = json.loads(python("-m", "tools.audit_witness", "--frozen", "."))
    require(
        (witness["roots_checked"], witness["lp_lower_bound"], witness["optimum_tour_cost"])
        == (22, 33, 34),
        "Witness values changed",
    )
    print("PASS all 22 rooted partitions and optimal tours", flush=True)
    subprocess.run([*PYTHON, "-m", "unittest", "discover", "-s", "tests", "-v"], cwd=ROOT, check=True)
    compare_json("evidence/width-six-comparison.json", python("-m", "tools.compare_paper", "paper"))
    compare_json(
        "evidence/sharp35-comparison.json", python("-m", "tools.compare_paper", "paper", "--sharp")
    )
    compare_json("evidence/near-bound.json", python("-m", "tools.near_bound"))


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--cpp", action="store_true", help="also compile and run the direct cut checker")
    cli.add_argument("--lean", action="store_true", help="also build Lean with the pinned dependencies")
    cli.add_argument("--hashes", action="store_true", help="also check release hashes before replay")
    args = cli.parse_args()
    print(f"Python {sys.version.split()[0]}", flush=True)
    if args.hashes:
        checksums()
    computations()
    if args.cpp:
        cpp()
    if args.lean:
        subprocess.run([*PYTHON, "-m", "tools.verify_lean"], cwd=ROOT, check=True)
    print("PASS requested checks", flush=True)


if __name__ == "__main__":
    main()
