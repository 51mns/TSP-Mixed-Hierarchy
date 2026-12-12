"""Exact rooted critical-cut recognition on labelled 4-regular multigraphs.

The fast path contracts doubled links and K4 blocks, then flattens exactly
the aligned cycle interfaces. A separate implementation uses a spanning-tree
basis and exact XOR pair collisions to enumerate every four-edge cut.
"""

from __future__ import annotations

from collections import Counter, defaultdict, deque
from collections.abc import Iterable, Iterator, Sequence
from dataclasses import dataclass
from itertools import combinations, groupby
from operator import itemgetter

from .model import Edge, InputError, UnsupportedQuotient, edge_ids, vertex


@dataclass(frozen=True, slots=True)
class Node:
    members: int  # bitset, always excluding the exterior root vertex
    boundary: tuple[int, ...]
    kind: str
    children: tuple[int, ...] = ()
    internal: tuple[int, ...] = ()
    links: tuple[tuple[int, ...], ...] = ()  # k+1 pairs including both end pairs
    spokes: tuple[int, ...] = ()  # K5: exterior to children in K4 order


@dataclass(frozen=True, slots=True)
class Hierarchy:
    n: int
    edges: tuple[Edge, ...]
    root: int
    nodes: tuple[Node, ...]  # bottom up, top = V minus root
    tight_count: int

    def summary(self) -> dict[str, int]:
        counts = Counter(node.kind for node in self.nodes)
        heights: list[int] = []
        for node in self.nodes:
            heights.append(1 + max((heights[i] for i in node.children), default=-1))
        return {
            "tight": self.tight_count,
            "critical": len(self.nodes),
            "k5": counts["k5"],
            "cycle": counts["cycle"],
            "leaves": counts["leaf"],
            "depth": heights[-1],
        }


def members(mask: int) -> Iterator[int]:
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _tree_basis(n: int, edges: tuple[Edge, ...], root: int) -> tuple[list[int], list[int]]:
    """Return fundamental-cycle membership and rooted subtree for each ID."""
    adj: list[list[tuple[int, int]]] = [[] for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        adj[u].append((v, e))
        adj[v].append((u, e))
    parent = [-1] * n
    parent[root] = root
    incoming = [-1] * n
    order = [root]
    for v in order:
        for u, e in adj[v]:
            if parent[u] == -1:
                parent[u], incoming[u] = v, e
                order.append(u)
    if len(order) != n:
        raise InputError("disconnected support")
    # XORing the labels of chord endpoints up the tree finds the signatures
    # of tree edges, including length-two fundamental cycles on parallel IDs.
    delta = [0] * n
    sig = [0] * len(edges)
    side = [0] * len(edges)
    sub = [1 << v for v in range(n)]
    bit = 1
    for e, (u, v) in enumerate(edges):
        if e != incoming[u] and e != incoming[v]:
            sig[e] = bit
            delta[u] ^= bit
            delta[v] ^= bit
            bit <<= 1
    for v in reversed(order[1:]):
        e, u = incoming[v], parent[v]
        side[e], sig[e] = sub[v], delta[v]
        delta[u] ^= delta[v]
        sub[u] |= sub[v]
    # All cuts of a 4-regular graph are even. Zero signature is a bridge,
    # equal signatures on distinct IDs are equivalent to a two-edge cut.
    if 0 in sig or len(set(sig)) != len(sig):
        raise InputError("support has an edge cut of size below 4")
    return sig, side


def _tight(sig: list[int], side: list[int]) -> dict[int, tuple[int, ...]]:
    pairs = [(sig[i] ^ sig[j], i, j) for i, j in combinations(range(len(sig)), 2)]
    pairs.sort()
    result: dict[int, tuple[int, ...]] = {}
    for _, group in groupby(pairs, key=itemgetter(0)):
        for (_, a, b), (_, c, d) in combinations(group, 2):
            # Only one pairing of four distinct IDs has a < b < c < d.
            if b < c:
                mask = side[a] ^ side[b] ^ side[c] ^ side[d]
                result[mask] = (a, b, c, d)
    return result


def tight_cuts(n: int, edges: Iterable[Sequence[int]], root: int = 0) -> dict[int, tuple[int, ...]]:
    """All tight shores avoiding root, with their four boundary IDs."""
    ids = edge_ids(n, edges)
    return _tight(*_tree_basis(n, ids, vertex(root, n)))


def _critical(tight: dict[int, tuple[int, ...]], n: int) -> list[int]:
    # Greedily retain a laminar subfamily. A genuinely critical set can
    # never be skipped. The final test must still use ALL tight sets.
    outer = [0] * n
    candidates = []
    for s in sorted(tight, key=lambda s: (s.bit_count(), s)):
        if any(outer[v] & ~s for v in members(s)):
            continue
        candidates.append(s)
        for v in members(s):
            outer[v] = s
    return [
        s
        for s in candidates
        if s.bit_count() in (1, n - 1) or not any((s & t) and (s & ~t) and (t & ~s) for t in tight)
    ]


def _quotient(s: int, boundary: tuple[int, ...], kids: tuple[int, ...], nodes: list[Node]) -> Node:
    """Recover all links directly from the four incident IDs per child."""
    exterior = -1
    neighbors: dict[int, dict[int, list[int]]] = defaultdict(lambda: defaultdict(list))
    seen: dict[int, int] = {}
    for child in (*kids, exterior):
        for e in boundary if child == exterior else nodes[child].boundary:
            if e in seen:
                other = seen.pop(e)
                neighbors[other][child].append(e)
                neighbors[child][other].append(e)
            else:
                seen[e] = child
    if seen or len(neighbors) != len(kids) + 1:
        raise RuntimeError("inconsistent incidence in the critical partition")
    if len(kids) == 4 and all(len(row) == 4 for row in neighbors.values()):
        spokes = tuple(neighbors[exterior][v][0] for v in kids)
        internal = tuple(neighbors[u][v][0] for u, v in combinations(kids, 2))
        return Node(s, boundary, "k5", kids, internal, spokes=spokes)
    if len(kids) >= 2 and all(
        len(row) == 2 and all(len(pair) == 2 for pair in row.values()) for row in neighbors.values()
    ):
        order: list[int] = []
        links = []
        prev, cur = exterior, min(neighbors[exterior])
        while cur != exterior and len(order) < len(kids):
            order.append(cur)
            links.append(tuple(sorted(neighbors[prev][cur])))
            prev, cur = cur, next(x for x in neighbors[cur] if x != prev)
        if cur == exterior and len(order) == len(kids):
            links.append(tuple(sorted(neighbors[prev][exterior])))
            internal = tuple(e for pair in links[1:-1] for e in pair)
            return Node(s, boundary, "cycle", tuple(order), internal, tuple(links))
    raise UnsupportedQuotient(
        f"critical shore {list(members(s))} has unsupported quotient "
        f"on {len(kids) + 1} blocks (expected doubled cycle or simple K5)"
    )


def _assemble(
    n: int,
    edges: tuple[Edge, ...],
    root: int,
    cuts: dict[int, tuple[int, ...]],
    critical: list[int],
    count: int,
) -> Hierarchy:
    nodes: list[Node] = []
    owner = [-1] * n
    for s in critical:
        if s.bit_count() == 1:
            node = Node(s, cuts[s], "leaf")
        else:
            kids = tuple(sorted({owner[v] for v in members(s)}))
            if -1 in kids or sum(nodes[c].members for c in kids) != s:
                raise RuntimeError("critical children do not partition the shore")
            node = _quotient(s, cuts[s], kids, nodes)
        for v in members(s):
            owner[v] = len(nodes)
        nodes.append(node)
    return _finish(n, edges, root, nodes, count)


def _finish(n: int, edges: tuple[Edge, ...], root: int, nodes: list[Node], count: int) -> Hierarchy:
    if not nodes or nodes[-1].members != ((1 << n) - 1) ^ (1 << root):
        raise RuntimeError("missing top critical shore")
    owned = list(nodes[-1].boundary) + [e for node in nodes for e in node.internal]
    if sorted(owned) != list(range(len(edges))):
        raise RuntimeError("edge ownership is not a partition")
    return Hierarchy(n, edges, root, tuple(nodes), count)


def recognize_by_cuts(n: int, edges: Iterable[Sequence[int]], root: int = 0) -> Hierarchy:
    """Reference recognizer based on all four-edge cuts and crossing tests."""
    ids = edge_ids(n, edges)
    cuts = _tight(*_tree_basis(n, ids, vertex(root, n)))
    return _assemble(n, ids, root, cuts, _critical(cuts, n), len(cuts))


@dataclass(frozen=True, slots=True)
class _Block:
    members: int
    boundary: tuple[int, ...]
    children: tuple[int, ...] = ()
    end_pair: frozenset[int] | None = None


def _reducible(adj: dict[int, dict[int, int]], v: int, root: int) -> tuple[int, ...]:
    """One constant-size reduction containing v. Adjacency stores ID -> neighbor."""
    neighbors = Counter(adj[v].values())
    neighbors.pop(root, None)
    for u, count in neighbors.items():
        if count == 2:
            return v, u
    for triple in combinations(neighbors, 3):
        if all(b in adj[a].values() for a, b in combinations(triple, 2)):
            return (v, *triple)
    return ()


def _contract(n: int, ids: tuple[Edge, ...], root: int) -> tuple[dict[int, _Block], set[int]]:
    adj: dict[int, dict[int, int]] = {v: {} for v in range(n)}
    for e, (a, b) in enumerate(ids):
        adj[a][e], adj[b][e] = b, a
    raw = {v: _Block(1 << v, tuple(adj[v])) for v in adj if v != root}
    queue = deque(raw)
    skip: set[int] = set()
    fresh = n
    while queue and len(adj) > 2:
        v = queue.popleft()
        if v not in adj:
            continue
        block = _reducible(adj, v, root)
        if not block:
            continue
        outside = {e: u for a in block for e, u in adj[a].items() if u not in block}
        if len(outside) != 4:
            raise InputError("contractible block has an edge cut of size below 4")
        first = None
        if len(block) == 2:
            # For two cycle pieces, a shared vertex is a genuine critical
            # interface exactly when the two partitions are transversal.
            for a in block:
                group = frozenset(e for e in adj[a] if e in outside)
                if len(group) != 2:
                    raise InputError("invalid doubled-link boundary")
                if first is None:
                    first = group
                ends = raw[a].end_pair
                if ends is not None and len(ends & group) != 1:
                    skip.add(a)
        mask = sum(raw[a].members for a in block)
        raw[fresh] = _Block(mask, tuple(sorted(outside)), block, first)
        for a in block:
            del adj[a]
        adj[fresh] = outside
        for e, u in outside.items():
            adj[u][e] = fresh
        # All new adjacencies involve the newly contracted vertex.
        queue.append(fresh)
        fresh += 1
    if len(adj) != 2:
        _tree_basis(n, ids, root)  # distinguish a small cut from a wrong quotient
        raise UnsupportedQuotient(
            f"outside mixed class: no doubled pair or K4 reduction remains on {len(adj)} blocks"
        )
    return raw, skip


def recognize(n: int, edges: Iterable[Sequence[int]], root: int = 0) -> Hierarchy:
    """Build the rooted critical hierarchy without listing all tight sets."""
    ids = edge_ids(n, edges)
    vertex(root, n)
    raw, skip = _contract(n, ids, root)
    order = sorted(
        (b for b in raw if b not in skip), key=lambda b: (raw[b].members.bit_count(), raw[b].members)
    )
    number = {b: i for i, b in enumerate(order)}
    nodes: list[Node] = []
    tight_count = n - 1
    for b in order:
        item = raw[b]
        if not item.children:
            nodes.append(Node(item.members, item.boundary, "leaf"))
            continue
        # Traverse each erased binary node once, avoiding recursive depth and
        # repeated concatenation on long chains. Recover links from IDs.
        stack = list(item.children)
        children = []
        while stack:
            child = stack.pop()
            if child in skip:
                stack.extend(raw[child].children)
            else:
                children.append(number[child])
        node = _quotient(item.members, item.boundary, tuple(sorted(children)), nodes)
        nodes.append(node)
        k = len(children)
        tight_count += 1 if node.kind == "k5" else k * (k - 1) // 2
    return _finish(n, ids, root, nodes, tight_count)
