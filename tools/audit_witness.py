"""Verify the data and the two short lower-bound arguments for the 22-point example.

Run as python3 -m tools.audit_witness. With --frozen /path/to/fixed-artifact
also compare every critical shore and quotient partition to the pinned witness.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter
from hashlib import sha256
from itertools import combinations, pairwise
from pathlib import Path

from mixed_tsp.hierarchy import recognize, recognize_by_cuts
from mixed_tsp.model import load_instance
from mixed_tsp.tour import solve
from mixed_tsp.verify import verify

BASE = Path(__file__).resolve().parents[1]
TXT = "6d21c209061e51f40a9c4a5cc1a41b970f67ac4d1c47cc89a49a12664d655cc6"
JSON = "9459fa9b652a1183c53d9f1d6cbc5b380e3e48f9222b591db6272c758bc93651"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def audit(frozen: Path | None) -> dict:
    x = load_instance(BASE / "examples/witness22.json")
    graph = Counter(x.edges)
    n = x.n
    text = f"{n} {len(graph)}\n" + "".join(f"{u} {v} {m}\n" for (u, v), m in sorted(graph.items()))
    check(
        sha256(text.encode()).hexdigest() == TXT, "edge multiplicities differ from frozen instance.txt"
    )
    pinned = None
    if frozen is not None:
        folder = frozen / "witness"
        check((folder / "instance.txt").read_bytes() == text.encode(), "incorrect witness file")
        raw = (folder / "instance.json").read_bytes()
        check(sha256(raw).hexdigest() == JSON, "incorrect original quotient file")
        pinned = json.loads(raw)
    match = {e for e in graph if graph[e] == 2}
    cycles = {e for e in graph if graph[e] == 1}
    check(len(match) == 11 and len({a for e in match for a in e}) == n == 22, "not a perfect matching")
    check(x.scale == 1, "expected integer costs")
    for e in combinations(range(n), 2):
        u, v = e
        check(x.cost[u][v] == (1 if e in match else 2 if e in cycles else 3), "wrong metric pattern")
    adj: list[set[int]] = [set() for _ in range(n)]
    for u, v in cycles:
        adj[u].add(v)
        adj[v].add(u)
    check(all(len(row) == 2 for row in adj), "cycle edges do not have degree two")
    components = []
    remaining = set(range(n))
    while remaining:
        todo = [min(remaining)]
        seen = set(todo)
        while todo:
            for w in adj[todo.pop()] - seen:
                todo.append(w)
                seen.add(w)
        remaining -= seen
        components.append(seen)
    check(sorted(map(len, components)) == [9, 13], "wrong cycle lengths")
    side = min(components, key=len)
    crossing = {e for e in match if len(side.intersection(e)) == 1}
    check(len(crossing) == 9, "wrong parity obstruction")
    # For any subtour point y, y(E)=22 and y_e<=1 by the degree and
    # two-vertex cut constraints. c*y=44-y(M)+y(Z)>=33. Equality forces
    # all M and no Z. For a tour this makes exactly 9 crossings of 'side'.
    hk = 2 * n - len(match)
    check(hk == x.x_cost == 33 and len(crossing) % 2 == 1, "lower bound failed")
    results = []
    for r in range(n):
        h = recognize(n, x.edges, r)
        check(h == recognize_by_cuts(n, x.edges, r), "recognizers disagree")
        if pinned is not None:
            reference = pinned["roots"][r]
            check(reference["root"] == r and reference["critical"] == len(h.nodes), "root mismatch")
            expected = {q["cluster"]: (q["type"], sorted(q["blocks"])) for q in reference["quotients"]}
            actual = {
                node.members: (
                    "K5" if node.kind == "k5" else "doubled_triangle",
                    sorted(
                        [((1 << n) - 1) ^ node.members] + [h.nodes[i].members for i in node.children]
                    ),
                )
                for node in h.nodes
                if node.kind != "leaf"
            }
            check(actual == expected, f"partition mismatch at {r}")
        out = solve(x, r)
        result = verify(x, out)
        check(result["tour_cost"] == str(hk + 1), "tour does not attain the integer lower bound")
        tour = out["tour"]
        used = [tuple(sorted(e)) for e in pairwise(tour)]
        tally = Counter(x.cost[u][v] for u, v in used)
        results.append(
            {
                "root": r,
                "euler_cost": out["euler_cost"],
                "tour_cost": out["tour_cost"],
                "by_edge_cost": dict(sorted(tally.items())),
                "tour": tour,
            }
        )
    return {
        "instance_txt_sha256": TXT,
        "compared_original_partitions": pinned is not None,
        "cycle_vertex_sets": [sorted(c) for c in components],
        "matching_crossing": sorted(crossing),
        "matching_within": sorted(match - crossing),
        "lp_lower_bound": hk,
        "x_cost": str(x.x_cost),
        "unique_lp_optimum": True,
        "integer_lower_bound": hk + 1,
        "optimum_tour_cost": hk + 1,
        "bound_4_3": str(x.bound),
        "roots_checked": len(results),
        "results": results,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--frozen", type=Path)
    print(json.dumps(audit(parser.parse_args().frozen), indent=2))
