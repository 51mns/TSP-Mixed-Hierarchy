"""Reproducible instances built by replacing a vertex with a K4 or doubled path."""

from __future__ import annotations

from itertools import combinations, pairwise
from random import Random


def doubled(n: int) -> list[tuple[int, int]]:
    return [(v, (v + 1) % n) for v in range(n) for _ in range(2)]


def substitute(
    n: int, edges: list[tuple[int, int]], v: int, kind: str, k: int, rng: Random
) -> tuple[int, list[tuple[int, int]]]:
    incident = [i for i, pair in enumerate(edges) if v in pair]
    if len(incident) != 4:
        raise ValueError("vertex to expand must have degree 4")
    rng.shuffle(incident)
    if kind == "k5":
        block = [v, n, n + 1, n + 2]
        attach = block
        extra = list(combinations(block, 2))
    elif kind == "cycle" and k >= 2:
        block = [v] + list(range(n, n + k - 1))
        attach = [block[0]] * 2 + [block[-1]] * 2
        extra = list(pairwise(block)) * 2
    else:
        raise ValueError("expected K5 or a cycle with at least two children")
    result = list(edges)
    for e, child in zip(incident, attach):
        a, b = result[e]
        result[e] = (child if a == v else a, child if b == v else b)
    result.extend(extra)
    return n + len(block) - 1, result


def generated(seed: int, steps: int = 3, max_path: int = 6) -> dict:
    """The first substitution ensures that both quotient types are present."""
    rng = Random(seed)
    n = 5
    edges = list(combinations(range(n), 2))
    for j in range(steps):
        kind = "cycle" if j == 0 or rng.randrange(2) else "k5"
        n, edges = substitute(n, edges, rng.randrange(n), kind, rng.randint(2, max_path), rng)
    rng.shuffle(edges)
    edges = [e if rng.randrange(2) else e[::-1] for e in edges]
    # Random L1 distances, with zero between distinct coincident points permitted.
    pts = [(rng.randint(-30, 30), rng.randint(-30, 30)) for _ in range(n)]
    cost = [[abs(a - c) + abs(b - d) for c, d in pts] for a, b in pts]
    return {"n": n, "cost": cost, "edges": edges}
