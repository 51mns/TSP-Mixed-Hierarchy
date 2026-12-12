"""A sharp mixed family with a unique half-integral LP optimum.

See paper/tsp.tex for the all-k proof. All costs below are integers.
Default: audit nine family members. --instance K: print an input for mixed_tsp.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from mixed_tsp.hierarchy import recognize, recognize_by_cuts
from mixed_tsp.model import Instance, load_instance
from mixed_tsp.tour import solve
from mixed_tsp.verify import verify
from tools.compare_tours import exact_tour

ROOT = Path(__file__).resolve().parents[1]
W_PATH = (13, 12, 15, 14, 2, 3, 9, 21, 7, 6, 18, 19, 8, 20, 5, 4, 16, 17, 10, 11, 1)


def base(k: int) -> Instance:
    if k < 4:
        raise ValueError("the path argument assumes k >= 4")
    size = 3 * (k + 1)
    edges = [(0, 1), (1, 2), (2, 0), (size - 3, size - 2), (size - 2, size - 1), (size - 1, size - 3)]
    edges += [(i, i + 3) for i in range(size - 3)] * 2
    neighbors: list[set[int]] = [set() for _ in range(size)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    distances = []
    for i in range(size):
        row = [-1] * size
        row[i] = 0
        queue = deque([i])
        while queue:
            u = queue.popleft()
            for v in neighbors[u]:
                if row[v] < 0:
                    row[v] = row[u] + 1
                    queue.append(v)
        if min(row) < 0:
            raise ArithmeticError("base graph disconnected")
        distances.append(row)
    return Instance.from_edges(size, edges, distances)


def splice(k: int) -> tuple[Instance, Instance, Instance, list[int], list[int]]:
    b = base(k)
    w = load_instance(ROOT / "examples/witness22.json")
    # Labels 1 through 21 are the non-root witness vertices. All other labels
    # belong to the base, with 0_B retaining its name and 3_B removed.
    n = b.n + w.n - 2
    p = [0, *([3] * 21), *[v for v in range(1, b.n) if v != 3]]
    q = [0, *range(1, 22), *([0] * (b.n - 2))]
    label = {p[v]: v for v in range(n) if not q[v]}
    edges = [(label[i], label[j]) for i, j in b.edges if 3 not in (i, j)]
    edges += [(i, j) for i, j in w.edges if 0 not in (i, j)]
    glue = [(0, 13), (0, 13), (label[6], 1), (label[6], 8)]
    allowed = {tuple(sorted(pair)) for pair in glue}
    edges.extend(glue)

    def price(i: int, j: int) -> int:
        bad = (bool(q[i]) != bool(q[j])) and (min(i, j), max(i, j)) not in allowed
        return n * b.cost[p[i]][p[j]] + w.cost[q[i]][q[j]] + int(i != j) + int(bad)

    x = Instance.from_edges(n, edges, [[price(i, j) for j in range(n)] for i in range(n)])
    for projection, original in [(p, b), (q, w)]:
        counts = Counter(
            tuple(sorted((projection[i], projection[j])))
            for i, j in x.edges
            if projection[i] != projection[j]
        )
        if counts != Counter(original.edges):
            raise ArithmeticError("projection did not recover the original half-copy solution")
    return x, b, w, p, q


def lp_certificate(x: Instance, w: Instance, q: list[int]) -> int:
    """Twice each vertex potential/cut multiplier is integral. Check every edge."""
    # A is the base fragment. Price its cut, the cut A + {13}, and the ten
    # internal matching pair cuts. All other inequalities have price zero.
    n = x.n
    a = {i for i in range(n) if not q[i]}
    pi2 = [n + 1 if i in a else 2 for i in range(n)]
    cuts = [(a, n + 1), (a | {13}, 1)]
    cuts.extend((set(pair), 1) for pair, m in Counter(w.edges).items() if 0 not in pair and m == 2)
    if len(cuts) != 12 or any(not 0 < len(s) < n or v <= 0 for s, v in cuts):
        raise ArithmeticError("wrong cut prices")
    for side, _ in cuts:
        if sum((i in side) != (j in side) for i, j in x.edges) != 4:
            raise ArithmeticError("dual uses a nontight cut")
    for i, j in combinations(range(n), 2):
        load = pi2[i] + pi2[j] + sum(v for s, v in cuts if (i in s) != (j in s))
        if load > 2 * x.cost[i][j]:
            raise ArithmeticError("dual inequality fails")
    lower = sum(pi2) + sum(v for _, v in cuts)
    if x.scale != 1 or x.x_cost != lower:
        raise ArithmeticError("primal and dual values differ")
    return lower


def optimal_tour(k: int, x: Instance, b: Instance, w: Instance, p: list[int], q: list[int]) -> list[int]:
    # Columns 0 and 1 go straight through. Column 2 returns on its own edges,
    # omitting the last link. Shortcut to first visits, preserving 0, 3, 6.
    walk = list(range(0, 3 * k + 1, 3)) + [3 * k + 2] + list(range(3 * k + 1, 0, -3))
    walk += list(range(2, 3 * k, 3)) + list(range(3 * k - 4, 1, -3)) + [0]
    order = list(dict.fromkeys(walk))
    if (
        sorted(order) != list(range(b.n))
        or order[:3] != [0, 3, 6]
        or b.walk_cost([*order, 0]) != 4 * k + 2
    ):
        raise ArithmeticError("incorrect base tour")
    if sorted(W_PATH) != list(range(1, 22)) or w.walk_cost([0, *W_PATH, 0]) != 34:
        raise ArithmeticError("incorrect witness tour")
    label = {p[i]: i for i in range(x.n) if not q[i]}
    tour = [0, *W_PATH, *[label[v] for v in order[2:]], 0]
    if sorted(tour[:-1]) != list(range(x.n)) or x.walk_cost(tour) != x.n * (4 * k + 3) + 34:
        raise ArithmeticError("incorrect spliced tour")
    return tour


def check(k: int) -> dict:
    x, b, w, p, q = splice(k)
    n = x.n
    if n != 3 * k + 23 or len(set(x.edges)) != n + 14:
        raise ArithmeticError("wrong support size")
    roots = range(n) if k == 4 else range(1)
    for r in roots:
        h = recognize(n, x.edges, r)
        if h != recognize_by_cuts(n, x.edges, r) or h.summary()["k5"] != 3 or not h.summary()["cycle"]:
            raise ArithmeticError("expected a mixed hierarchy")
    hk = lp_certificate(x, w, q)
    if hk != n * (3 * k + 4) + 33:
        raise ArithmeticError("objective differs from the claimed formula")
    oracle = exact_tour(b) if k == 4 else None
    if oracle is not None and oracle != 4 * k + 2:
        raise ArithmeticError("subset DP disagrees with the base walk bound")
    tour = optimal_tour(k, x, b, w, p, q)
    opt = int(x.walk_cost(tour))
    solution = solve(x)
    result = verify(x, solution, all_cuts=True, with_lp=False)
    value = Fraction(result["tour_cost"])
    if not opt <= value <= x.bound or 4 * hk - 3 * opt != 7 * n + 30:
        raise ArithmeticError("invalid tour interval")
    return {
        "k": k,
        "n": n,
        "support_pairs": len(set(x.edges)),
        "root_zero": solution["hierarchy"],
        "roots_with_both_recognizers": len(roots),
        "base_opt_by_subset_dp": None if oracle is None else str(oracle),
        "hk_by_12_cut_certificate": hk,
        "opt_by_projections_and_tour": opt,
        "opt_over_hk": str(Fraction(opt, hk)),
        "dp_euler": solution["euler_cost"],
        "dp_tour": solution["tour_cost"],
        "dp_attains_opt": value == opt,
        "optimal_tour": tour,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--instance", type=int, metavar="K")
    args = parser.parse_args()
    if args.instance is not None:
        instance, *_ = splice(args.instance)
        print(json.dumps(dict(n=instance.n, edges=instance.edges, cost=instance.cost)))
    else:
        print(json.dumps([check(k) for k in (4, 5, 6, 8, 12, 16, 24, 50, 100)], indent=2))
