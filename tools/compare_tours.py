"""Compare the mixed hierarchy algorithm with an independent exact TSP oracle.

Subset DP here is exponential and is deliberately confined to small experiments.
Every graph has a K5 and a doubled cycle. The same topology receives three metrics.
"""

from __future__ import annotations

import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random

from mixed_tsp.model import Instance, parse_instance
from mixed_tsp.tour import sample, solve
from mixed_tsp.verify import verify
from tools.instances import generated


def exact_tour(x: Instance) -> Fraction:
    """Usual subset / last-vertex recurrence on the complete distance matrix."""
    n = x.n
    if n > 16:
        raise ValueError("this small-instance oracle is exponential")
    # The mask indexes vertices 1..n-1. A submask always precedes its parent.
    dp: list[dict[int, int]] = [{0: 0}]
    for mask in range(1, 1 << (n - 1)):
        row = {}
        remaining = mask
        while remaining:
            bit = remaining & -remaining
            v = bit.bit_length()
            row[v] = min(value + x.cost[last][v] for last, value in dp[mask ^ bit].items())
            remaining ^= bit
        dp.append(row)
    return Fraction(min(value + x.cost[v][0] for v, value in dp[-1].items()), x.scale)


def metric(data: dict, family: str, seed: int) -> Instance:
    n = data["n"]
    if family == "l1":
        return parse_instance(data)
    copies = Counter(tuple(sorted(e)) for e in data["edges"])
    rng = Random(91891 + seed)
    p = [rng.randint(4, 10) for _ in range(n)]
    matrix = [[0] * n for _ in range(n)]
    for u, v in combinations(range(n), 2):
        a = copies[u, v]
        if family == "flat":
            # pi=1. A cost-one two-step path can shorten a nonedge to two.
            c = 3 - a
            if not a and any(
                copies[tuple(sorted((u, k)))] == copies[tuple(sorted((v, k)))] == 2 for k in range(n)
            ):
                c = 2
        elif family == "weighted":
            # A triangle has at least 2*min(p) - 2 - 2 - 4 slack.
            delta = (rng.randint(1, 4), 0, -rng.randint(1, 2))[a]
            c = p[u] + p[v] + delta
        else:
            raise ValueError(family)
        matrix[u][v] = matrix[v][u] = c
    return Instance.from_edges(n, data["edges"], matrix)


def fixture(seed: int) -> dict:
    return generated(seed, 1 + seed % 3, max_path=4)


def run(count: int = 24) -> dict:
    families = ["flat", "weighted", "l1"]
    details: dict[str, list[dict]] = {key: [] for key in families}
    for seed in range(count):
        data = fixture(seed)
        for family in families:
            x = metric(data, family, seed)
            answer = solve(x)
            checked = verify(x, answer, all_cuts=True)
            hk = checked["held_karp"]
            if not answer["hierarchy"]["k5"] or not answer["hierarchy"]["cycle"]:
                raise ArithmeticError("missing quotient type")
            if family != "l1" and hk["x_optimal"] != "proved":
                raise ArithmeticError("known tight dual certificate missed")
            oracle = exact_tour(x)
            draw = sample(x, seed=seed)
            verify(x, draw, all_cuts=True, with_lp=False)
            cost = Fraction(answer["tour_cost"])
            h = Fraction(answer["euler_cost"])
            expected = Fraction(draw["expected_euler_cost"])
            if not (
                0 < oracle <= cost <= h <= expected <= x.bound and Fraction(hk["lower_bound"]) <= oracle
            ):
                raise ArithmeticError((family, seed, oracle, cost, h, expected, x.bound))
            details[family].append(
                {
                    "seed": seed,
                    "n": x.n,
                    "x": str(x.x_cost),
                    "x_optimal": hk["x_optimal"],
                    "lp_lower_bound": hk["lower_bound"],
                    "opt": str(oracle),
                    "tour": str(cost),
                    "euler": str(h),
                    "expected_euler": str(expected),
                    "sample": draw["tour_cost"],
                    "tour_over_opt": str(cost / oracle),
                    "opt_over_x": str(oracle / x.x_cost),
                    "bound": str(x.bound),
                }
            )
    summary = {}
    for family, rows in details.items():
        worst = max(rows, key=lambda r: Fraction(r["tour_over_opt"]))
        summary[family] = {
            "instances": len(rows),
            "x_optimal_proved": sum(r["x_optimal"] == "proved" for r in rows),
            "tour_is_optimal": sum(r["tour"] == r["opt"] for r in rows),
            "max_tour_over_opt": worst["tour_over_opt"],
            "max_ratio_seed": worst["seed"],
            "max_opt_over_x": str(max(Fraction(r["opt_over_x"]) for r in rows)),
            "samples_over_bound": sum(Fraction(r["sample"]) > Fraction(r["bound"]) for r in rows),
        }
    return {
        "root": 0,
        "topologies": count,
        "instances": count * len(families),
        "min_n": min(r["n"] for r in details["flat"]),
        "max_n": max(r["n"] for r in details["flat"]),
        "summary": summary,
        "details": details,
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
