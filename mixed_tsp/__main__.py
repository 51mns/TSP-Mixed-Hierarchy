"""Command-line interface. JSON on stdout, diagnostics on stderr."""

from __future__ import annotations

import argparse
import sys
from importlib.resources import files
from pathlib import Path

from .exact import dump_json, load_json, ratio_text
from .hierarchy import members, recognize
from .model import Instance, load_instance, parse_instance, rational
from .tour import sample, solve
from .verify import CertificateError, add_lp_bound, verify


def cli() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="python3 -m mixed_tsp", description="Mixed hierarchy TSP rounding")
    commands = p.add_subparsers(dest="command", required=True)
    commands.add_parser("demo", help="solve and verify all 22 roots of the bundled instance")
    for name, purpose in [
        ("solve", "deterministically minimize and shortcut"),
        ("sample", "draw once using exact conditional distributions"),
        ("verify", "check a saved result without running the DP optimizer"),
        ("inspect", "list critical sets, boundary edge IDs and quotient types"),
    ]:
        cmd = commands.add_parser(name, help=purpose)
        cmd.add_argument("instance", type=Path)
        if name == "verify":
            cmd.add_argument("result", type=Path)
            cmd.add_argument(
                "--all-cuts",
                action="store_true",
                default=None,
                help="force the independent cut-space check also above 256 vertices",
            )
        if name == "sample":
            cmd.add_argument("--seed", type=int, help="use a reproducible pseudorandom stream")
        if name == "solve":
            cmd.add_argument("--root", default="0", help="exterior vertex ID, or all")
        elif name != "verify":
            cmd.add_argument("--root", default=0, type=int)
        cmd.add_argument("-o", "--output", type=Path, help="write JSON to this file")
    return p


def _best(reports: list[dict]) -> int:
    return min(
        range(len(reports)),
        key=lambda i: (
            rational(reports[i]["tour_cost"]),
            rational(reports[i]["euler_cost"]),
            i,
        ),
    )


def _verify(x: Instance, report: object, all_cuts: bool | None = None) -> dict:
    if isinstance(report, dict) and report.get("method") == "all_roots":
        runs = report.get("results")
        if not isinstance(runs, list) or len(runs) != x.n:
            raise CertificateError("expected exactly one DP result per root")
        checked = []
        for i, row in enumerate(runs):
            proof = verify(x, row, all_cuts=all_cuts, with_lp=False)
            if proof["method"] != "dp" or proof["root"] != i:
                raise CertificateError("missing DP result or roots out of order")
            checked.append(proof)
        best = _best(runs)
        if type(report.get("best_root")) is not int or report["best_root"] != best:
            raise CertificateError("incorrect best root")
        checked_all = {
            "verified": True,
            "roots": len(checked),
            "best_root": best,
            "best_cost": checked[best]["tour_cost"],
            "results": checked,
        }
        add_lp_bound(x, checked_all, rational(checked[best]["tour_cost"]))
        return checked_all
    return verify(x, report, all_cuts=all_cuts)


def _all_roots(x: Instance) -> dict:
    reports = [solve(x, root) for root in range(x.n)]
    return {"method": "all_roots", "best_root": _best(reports), "results": reports}


def demo() -> dict:
    data = files("mixed_tsp").joinpath("data").joinpath("witness22.json")
    x = parse_instance(load_json(data.read_text(encoding="utf-8")))
    runs = _all_roots(x)
    proof = _verify(x, runs, all_cuts=True)
    best = runs["results"][proof["best_root"]]
    return {
        "example": "witness22",
        "roots_verified": proof["roots"],
        "held_karp_lower_bound": proof["held_karp"]["lower_bound"],
        "x_optimal": proof["held_karp"]["x_optimal"],
        "x_cost": best["x_cost"],
        "bound_4_3": best["bound_4_3"],
        "tour_cost": best["tour_cost"],
        "roots_at_best_cost": sum(row["tour_cost"] == best["tour_cost"] for row in runs["results"]),
        "tour": best["tour"],
    }


def run(args: argparse.Namespace) -> dict:
    if args.command == "demo":
        return demo()
    x = load_instance(args.instance)
    if args.command == "verify":
        return _verify(x, load_json(args.result.read_text(encoding="utf-8")), args.all_cuts)
    if args.command == "inspect":
        h = recognize(x.n, x.edges, args.root)
        return {
            "n": x.n,
            "root": h.root,
            "x_cost": ratio_text(x.x_cost),
            "bound_4_3": ratio_text(x.bound),
            "hierarchy": h.summary(),
            "edges": h.edges,
            "nodes": [
                {
                    "id": i,
                    "vertices": list(members(node.members)),
                    "kind": node.kind,
                    "boundary": node.boundary,
                    "children": node.children,
                    "internal": node.internal,
                    "links": node.links,
                    "spokes": node.spokes,
                }
                for i, node in enumerate(h.nodes)
            ],
        }
    if args.command == "sample":
        return sample(x, args.root, args.seed)
    if args.root == "all":
        return _all_roots(x)
    return solve(x, int(args.root))


def main() -> int:
    args = cli().parse_args(sys.argv[1:] or ["demo"])
    try:
        if getattr(args, "output", None) is not None:
            for source in (args.instance, getattr(args, "result", None)):
                if source is not None and (
                    source.resolve() == args.output.resolve()
                    or (args.output.exists() and args.output.samefile(source))
                ):
                    raise ValueError("output must be different from the input files")
        report = run(args)
        data = dump_json(report)
        if getattr(args, "output", None) is None:
            sys.stdout.write(data)
        else:
            args.output.write_text(data, encoding="utf-8")
        return 0
    except (OSError, ValueError, OverflowError) as exc:
        print(f"mixed_tsp: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
