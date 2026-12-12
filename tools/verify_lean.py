"""Clean replay of the pinned 65-module proof and all local extensions."""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
PROOF = HERE / "lean"
RECORDS = HERE / "evidence"
MATHLIB = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
FIXED_HASH = "72a176c11391493e885b56ebd2e0a5a0e29147c9e693f711a29901b5722eb9c0"
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(ok: bool, message: str) -> None:
    if not ok:
        raise SystemExit(message)


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_manifest(base: Path, expected: str) -> list[str]:
    manifest = RECORDS / "upstream.sha256"
    require(sha(manifest) == expected, f"Unexpected manifest in {base}")
    files: list[str] = []
    for line in manifest.read_text(encoding="utf-8").splitlines():
        digest, name = line.split(maxsplit=1)
        require(sha(base / name) == digest, f"Changed pinned input {name}")
        files.append(name)
    return files


def ordered_modules() -> list[str]:
    todo: dict[str, set[str]] = {}
    for src in sorted(PROOF.glob("*.lean")):
        text = src.read_text(encoding="utf-8")
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", text), str(src))
        todo[src.stem] = set(re.findall(r"^import\s+(\w+)", text, re.MULTILINE))
    result = []
    while todo:
        ready = [name for name, deps in todo.items() if not deps.intersection(todo)]
        require(bool(ready), "Cycle in extension imports")
        for name in ready:
            result.append(name)
            del todo[name]
    return result


def check_axioms(log: Path, modules: int, reports: int, endpoints: tuple[str, ...]) -> int:
    text = log.read_text(encoding="utf-8")
    require(text.count("\nBuilding ") == modules, f"Module count mismatch in {log}")
    require("sorryAx" not in text and "declaration uses 'sorry'" not in text, f"Placeholder in {log}")
    groups = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", text)
    require(bool(groups), f"No theorem audit in {log}")
    for group in groups:
        require({a.strip() for a in group.split(",")} <= STD_AXIOMS, f"Unexpected axioms {group}")
    count = len(groups) + text.count("does not depend on any axioms")
    require(count == reports, f"Expected {reports} dependency reports, found {count} in {log}")
    for endpoint in endpoints:
        require(
            f"'{endpoint}' depends on axioms:" in text
            or f"'{endpoint}' does not depend on any axioms" in text,
            f"Missing audit for {endpoint}",
        )
    return count


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--fixed", type=Path, default=os.environ.get("TSP_FIXED_DIR", HERE))
    for name, var in [
        ("mathlib", "TSP_MATHLIB_DIR"),
        ("lean-bin", "TSP_LEAN_BIN_DIR"),
    ]:
        cli.add_argument(
            "--" + name,
            type=Path,
            default=os.environ.get(var),
            required=not os.environ.get(var),
            help=f"directory (or {var})",
        )
    args = cli.parse_args()
    fixed, mathlib, lean_bin = (p.resolve() for p in (args.fixed, args.mathlib, args.lean_bin))
    files = check_manifest(fixed, FIXED_HASH)
    require(sum(name.endswith(".lean") for name in files) == 65, "Expected 65 fixed modules")
    git = ["git", "-C", str(mathlib)]
    require(
        subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip() == MATHLIB,
        "Unexpected mathlib revision",
    )
    require(
        not subprocess.check_output([*git, "status", "--porcelain", "--untracked-files=no"]),
        "Tracked mathlib files have local changes",
    )
    lean = str(lean_bin / "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    require("version 4.24.0," in version, version)
    print(
        f"Verified {len(files)} pinned inputs (65 modules, replay script, two witness files). {version}",
        flush=True,
    )
    (HERE / ".build").mkdir(exist_ok=True)
    build = Path(tempfile.mkdtemp(prefix="replay-", dir=HERE / ".build"))
    frozen, extension = build / "fixed", build / "extension"
    extension.mkdir()
    env = dict(
        os.environ,
        TSP_BUILD_DIR=str(frozen),
        TSP_LEAN_BIN_DIR=str(lean_bin),
        TSP_MATHLIB_DIR=str(mathlib),
    )
    log = build / "frozen-lean.log"
    print(f"Rebuilding pinned sources. Log: {log}", flush=True)
    with log.open("w") as out:
        subprocess.run(
            ["sh", str(fixed / "verify.sh")],
            cwd=fixed,
            env=env,
            check=True,
            stdout=out,
            stderr=subprocess.STDOUT,
        )
    count = check_axioms(
        log,
        65,
        188,
        (
            "AIMath.TSP.mixed_spanning_even",
            "AIMath.TSP.mixed_four_thirds_halfCopy",
            "AIMath.TSP.mixed_four_thirds_heldKarp",
            "TSPK5.every_certificate_is_valid",
        ),
    )
    print(f"OK: 65 frozen modules, {count} dependency reports", flush=True)
    env["LEAN_PATH"] = os.pathsep.join(
        str(p)
        for p in [
            extension,
            frozen,
            mathlib / ".lake/build/lib/lean",
            *sorted((mathlib / ".lake/packages").glob("*/.lake/build/lib/lean")),
        ]
    )
    modules = ordered_modules()
    require(len(modules) == 22, "Expected 22 extension modules in this version")
    log = build / "extension-lean.log"
    print(f"Rebuilding {len(modules)} extension modules. Log: {log}", flush=True)
    fingerprints: list[str] = []
    with log.open("w") as out:
        print(version, file=out)
        print(f"mathlib {MATHLIB}", file=out)
        print(f"fixed manifest {FIXED_HASH}", file=out)
        for module in modules:
            src = f"{module}.lean"
            fingerprints.append(f"{sha(PROOF / src)}  lean/{src}")
            print(f"\nBuilding {module}", file=out, flush=True)
            subprocess.run(
                [lean, "-DwarningAsError=true", "-o", str(extension / f"{module}.olean"), src],
                cwd=PROOF,
                env=env,
                check=True,
                stdout=out,
                stderr=subprocess.STDOUT,
            )
    count = check_axioms(
        log,
        len(modules),
        107,
        (
            "AIMath.TSP.Bellman.compressed_four_thirds",
            "AIMath.TSP.Bellman.all_even_attained",
            "AIMath.TSP.SharpPaths.base_walk_lower_bound",
            "AIMath.TSP.Splice.Geometry.unique",
            "AIMath.TSP.SharpReroot.k5_count_root_invariant",
            "AIMath.TSP.SharpLimit.sharp",
        ),
    )
    require(all(sha(HERE / row[66:]) == row[:64] for row in fingerprints), "Proof edited during replay")
    check_manifest(fixed, FIXED_HASH)
    (build / "lean-sources.sha256").write_text("\n".join(fingerprints) + "\n", encoding="utf-8")
    print(f"OK: {len(modules)} extension modules, {count} dependency reports", flush=True)


if __name__ == "__main__":
    main()
