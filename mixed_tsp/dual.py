"""Exact, optional dual witness for the supplied feasible half-copy point.

Only vertex potentials and bounds y_uv <= 1 are used. A failed search is
inconclusive for the full subtour LP, which also has general cut multipliers.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Sequence
from fractions import Fraction
from heapq import nsmallest

from .exact import ratio_text
from .model import Instance


def lower_bound(x: Instance, q: Sequence[int]) -> Fraction:
    """Check by weak duality. q_v means 2 * x.scale * vertex_potential[v]."""
    if len(q) != x.n or any(type(p) is not int for p in q):
        raise ValueError("one integer potential per vertex is required")
    discount = sum(max(0, q[u] + q[v] - 2 * x.cost[u][v]) for u in range(x.n) for v in range(u))
    return Fraction(2 * sum(q) - discount, 2 * x.scale)


def _tight_potentials(x: Instance) -> list[int] | None:
    """Find complementary vertex potentials via signed difference constraints.

    D[v] and D[n+v] are independent until symmetrization. An upper constraint
    p_u+p_v <= c becomes D[u]-D[n+v] <= c and D[v]-D[n+u] <= c.
    The reversed inequalities encode lower constraints. A zero-weight source
    has already reached every signed vertex. Negative cycle means infeasible.
    """
    copies = Counter(x.edges)
    n = x.n
    d = [0] * (2 * n)
    # Scan the dense graph implicitly, without allocating arcs as objects.
    for _ in range(2 * n):
        changed = False
        for u in range(n):
            for v in range(u):
                a = copies[v, u]
                c = x.cost[u][v]
                if a < 2:
                    if d[u] > d[n + v] + c:
                        d[u] = d[n + v] + c
                        changed = True
                    if d[v] > d[n + u] + c:
                        d[v] = d[n + u] + c
                        changed = True
                if a > 0:
                    if d[n + u] > d[v] - c:
                        d[n + u] = d[v] - c
                        changed = True
                    if d[n + v] > d[u] - c:
                        d[n + v] = d[u] - c
                        changed = True
        if not changed:
            return [d[v] - d[n + v] for v in range(n)]
    return None


def certificate(x: Instance) -> dict:
    """Call after support feasibility is checked. Return a verifiable LP lower bound."""
    q = [nsmallest(2, (c for v, c in enumerate(row) if v != u))[1] for u, row in enumerate(x.cost)]
    bound = lower_bound(x, q)
    if bound < x.x_cost:
        candidate = _tight_potentials(x)
        if candidate is not None:
            q = candidate
            bound = lower_bound(x, q)
            if bound != x.x_cost:
                raise ArithmeticError("non-tight dual witness")
    if bound > x.x_cost:
        raise ArithmeticError("dual lower bound exceeds the feasible point")
    return {
        "lower_bound": ratio_text(bound),
        "x_optimal": "proved" if bound == x.x_cost else "unknown",
        "potential_denominator": 2 * x.scale,
        "potential_numerators": q,
    }
