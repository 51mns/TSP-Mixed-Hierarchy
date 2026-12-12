"""Recheck the published width-six implementation against the eight-state DP.

The explicitly supplied local paper directory must match the published SHA-256.
All paper source files stay untouched. Run with python3 -B -m tools.compare_paper.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
from fractions import Fraction
from hashlib import sha256
from itertools import permutations
from pathlib import Path

from mixed_tsp.model import load_instance, rational
from mixed_tsp.tour import solve
from mixed_tsp.verify import verify
from tools.near_bound import splice

PIN = "94d1d63bfa835c40ea9bd26c7d248274ad8b980e"
EXPECTED = "8fbd60213dea6470c039af7ab59046d7a5a53e11711c67645e089401021899cb"
BASE = Path(__file__).resolve().parents[1]


def small_certificate() -> dict:
    """Check the two strict minima independently of either hierarchy program."""
    x = load_instance(BASE / "examples/mixed6.json")
    if x.n != 6:
        raise ValueError("expected six vertices")
    all_tours = [(0, *p, 0) for p in permutations(range(1, x.n))]
    forced = [t for t in all_tours if t[1] == 5 or t[-2] == 5]
    a = min(map(x.walk_cost, all_tours))
    b = min(map(x.walk_cost, forced))
    if (len(all_tours), len(forced), a, b) != (120, 48, 182, 208):
        raise ArithmeticError("the independent six-vertex lower bounds changed")
    return {
        "starts_at": 0,
        "tour_count": len(all_tours),
        "minimum": str(a),
        "forced_edge": [0, 5],
        "forced_count": len(forced),
        "forced_minimum": str(b),
    }


def compare(paper_dir: Path, *, sharp: bool = False) -> dict:
    source = paper_dir / "support_dp.py"
    if sha256(source.read_bytes()).hexdigest() != EXPECTED:
        raise ValueError("expected the pinned public implementation")
    spec = importlib.util.spec_from_file_location("width_six_reference", source)
    if spec is None or spec.loader is None:
        raise ValueError("cannot load the pinned module")
    paper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(paper)
    results = {}
    checked = 0
    instances = (
        {"sharp35": splice(4)[0]}
        if sharp
        else {p.stem: load_instance(p) for p in sorted((BASE / "examples").glob("*.json"))}
    )
    for name, x in instances.items():
        tight = paper.cuts(x.n, x.edges)
        rows = []
        for root in range(x.n):
            other = paper.solve(x.n, x.edges, x.cost, root, known_cuts=tight)
            ours = solve(x, root)
            verify(x, ours, all_cuts=True, with_lp=False)
            lower = Fraction(other["support_cost"], x.scale)
            tour = other["tour"]
            if tour[0] != tour[-1] or sorted(tour[:-1]) != list(range(x.n)):
                raise ArithmeticError("not a Hamiltonian tour")
            if x.walk_cost(tour) != Fraction(other["tour_cost"], x.scale):
                raise ArithmeticError("reported shortcut cost differs from tour")
            if lower > rational(ours["euler_cost"]) or lower < x.walk_cost(tour):
                raise ArithmeticError("support inclusion or shortcut check failed")
            if lower != x.walk_cost(other["walk"]) or other["tight"] != ours["hierarchy"]["tight"]:
                raise ArithmeticError("inconsistent instance or cost")
            rows.append(
                {
                    "root": root,
                    "width_six_support": str(lower),
                    "eight_state_euler": ours["euler_cost"],
                    "width_six_tour": str(Fraction(other["tour_cost"], x.scale)),
                    "eight_state_tour": ours["tour_cost"],
                }
            )
            if name == "sharp35":
                if (
                    lower != 702
                    or ours["euler_cost"] != "739"
                    or min(x.walk_cost(tour), x.walk_cost(ours["tour"])) < 699
                ):
                    raise ArithmeticError("spliced family regression")
                if root == 0:
                    rows[-1]["witness"] = {
                        "width_six_walk": other["walk"],
                        "width_six_counts": other["multiplicities"],
                        "eight_state_walk": ours["euler"],
                        "eight_state_counts": ours["multiplicities"],
                        "eight_state_tour": ours["tour"],
                        "width_six_tour": other["tour"],
                    }
            if name == "mixed6" and root == 1:
                comparison = small_certificate()
                if (
                    str(lower) != comparison["minimum"]
                    or ours["euler_cost"] != comparison["forced_minimum"]
                ):
                    raise ArithmeticError("six-vertex costs do not match direct lower bounds")
                rows[-1]["witness"] = {
                    "direct_check": comparison,
                    "width_six_walk": other["walk"],
                    "width_six_counts": other["multiplicities"],
                    "eight_state_walk": ours["euler"],
                    "eight_state_counts": ours["multiplicities"],
                }
            checked += 1
        results[name] = rows
    return {
        "paper_commit": PIN,
        "support_dp_sha256": EXPECTED,
        "graph_root_pairs": checked,
        "results": results,
    }


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("paper_dir", type=Path)
    cli.add_argument(
        "--sharp", action="store_true", help="compare all roots of the k=4 spliced instance"
    )
    args = cli.parse_args()
    print(json.dumps(compare(args.paper_dir, sharp=args.sharp), indent=2))
