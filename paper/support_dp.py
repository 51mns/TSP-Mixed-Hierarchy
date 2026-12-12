"""Exact support tour for mixed critical hierarchies. Python 3.10+, stdlib.
Input to solve: n, list of undirected edge copies (u,v), symmetric nonnegative
metric matrix of integers/Fractions, root vertex. No LP solver or optimality test.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import json


def require(ok, message):
    if not ok:
        raise ValueError(message)


def cuts(n, edges):
    """Find all four-cuts as unoriented bipartitions by removing four IDs."""
    require(n >= 3 and len(edges) == 2*n, "size")
    adj = [[] for _ in range(n)]
    for j, (a, b) in enumerate(edges):
        require(0 <= a < n and 0 <= b < n and a != b, "bad edge")
        adj[a].append((j, b))
        adj[b].append((j, a))
    require(all(len(a) == 4 for a in adj), "not 4-regular")
    whole = frozenset(range(n))
    def reach(skip):
        s = {0}
        todo = [0]
        for i in todo:
            for j, v in adj[i]:
                if j not in skip and v not in s:
                    s.add(v)
                    todo.append(v)
        return frozenset(s)
    # Each smaller deletion can be padded to three.
    for skip in combinations(range(len(edges)), 3):
        require(len(reach(skip)) == n, "a cut smaller than four")
    result = set()
    for skip in combinations(range(len(edges)), 4):
        side = reach(skip)
        if side != whole:
            result.add(side)
    return result


def hierarchy(n, edges, tight, root):
    """Orient cuts, extract critical sets and refine every quotient."""
    V = frozenset(range(n))
    require(root in V, "unknown root")
    sets = [s if root not in s else V-s for s in tight]
    crit = [s for s in sets if all(s.isdisjoint(t) or s <= t or t <= s for t in sets)]
    crit.sort(key=lambda s: (len(s), sorted(s)))
    children = defaultdict(list)
    for s in crit:
        if s != V-{root}:
            children[next(t for t in crit if s < t)].append(s)
    nodes = {}
    kinds = Counter()
    def boundary(s):
        return tuple(i for i, (a,b) in enumerate(edges) if (a in s) != (b in s))
    def add(s, left=None, right=None):
        cut = boundary(s)
        require(len(cut) <= 6, "width")
        nodes[s] = (left, right, cut)
        return s
    def join(a,b):
        return add(a|b, a, b)
    add(frozenset([root]))
    for s in crit:
        if len(s) == 1:
            add(s)
            continue
        blocks = children[s] + [V-s]
        k = len(blocks)-1
        pos = {v:j for j,b in enumerate(blocks) for v in b}
        count = Counter(tuple(sorted((pos[u],pos[v]))) for u,v in edges if pos[u]!=pos[v])
        if k == 4 and len(count)==10 and set(count.values()) == {1}:
            kinds["K5"] += 1
            join(join(blocks[0],blocks[1]), join(blocks[2],blocks[3]))
        else:
            require(k>=2 and set(count.values())=={2}, "unsupported quotient")
            near = defaultdict(set)
            for a,b in count:
                near[a].add(b)
                near[b].add(a)
            require(all(len(near[i])==2 for i in range(k+1)), "not a cycle")
            prev, cur = k, min(near[k])
            order = []
            while cur!=k and cur not in order:
                order.append(cur)
                prev, cur = cur, min(near[cur]-{prev})
            require(cur==k and len(order)==k, "disconnected quotient")
            a=blocks[order[0]]
            for j in order[1:]:
                a=join(a,blocks[j])
            kinds["cycle"+str(k+1)] += 1
    join(V-{root},frozenset([root]))
    require(len(nodes)==2*n-1, "incomplete binary tree")
    return nodes, kinds


def merge(left, right, cross, outer, root):
    # Each active port is the part containing its inside endpoint.
    # Blocks of opposite children are disjoint even when labels agree.
    parts = [{(side,e) for e in block} for side,part in enumerate((left,right))
             for block in part]
    for e in cross:
        a = next(b for b in parts if (0,e) in b)
        b = next(b for b in parts if (1,e) in b)
        if a is not b:
            parts.remove(b)
            a.update(b)
    if root:
        return () if len(parts)==1 else None
    blocks = [tuple(sorted(e for side,e in p if e in outer)) for p in parts]
    if not all(blocks):
        return None
    return tuple(sorted(blocks))


def solve(n, edges, cost, root=0, *, known_cuts=None):
    """Return optimal support walk, its multiplicities and a shortcut tour.
    known_cuts is for regression tests reusing cuts(n,edges) on the same graph.
    """
    require(len(cost)==n and all(len(row)==n for row in cost), "matrix size")
    require(all(isinstance(x,(int,Fraction)) and x>=0 for row in cost for x in row),
            "use exact nonnegative rational costs")
    require(all(cost[i][i]==0 and cost[i][j]==cost[j][i] and
                cost[i][j]<=cost[i][k]+cost[k][j] for i,j,k in product(range(n),repeat=3)),
            "not a metric")
    tight = cuts(n,edges) if known_cuts is None else known_cuts
    nodes,kinds = hierarchy(n,edges,tight,root)
    weight = [cost[a][b] for a,b in edges]
    tables = {}
    V = frozenset(range(n))
    for s,(a,b,bound) in nodes.items():
        tab = tables[s] = {}
        if a is None:
            for x in product(range(3),repeat=len(bound)):
                if sum(x)>0 and sum(x)%2==0:
                    tab[x,(tuple(j for j,v in zip(bound,x) if v),)] = (0,None)
            continue
        A,B = nodes[a][2],nodes[b][2]
        common = sorted(set(A)&set(B))
        idx = defaultdict(list)
        for kb in tables[b]:
            right = dict(zip(B,kb[0]))
            idx[tuple(right[j] for j in common)].append((kb,right))
        for ka in tables[a]:
            left = dict(zip(A,ka[0]))
            values = tuple(left[j] for j in common)
            active = tuple(j for j in common if left[j])
            charge = sum(weight[j]*left[j] for j in active)
            for kb,right in idx.get(values,()):
                part = merge(ka[1],kb[1],active,bound,s==V)
                if part is None:
                    continue
                mult = left | right
                key = tuple(mult[j] for j in bound),part
                value = tables[a][ka][0]+tables[b][kb][0]+charge
                if key not in tab or value < tab[key][0]:
                    tab[key] = value,(ka,kb)
    optimum = tables[V][(),()][0]
    m = [None]*len(edges)
    todo = [(V,((),()))]
    for s,key in todo:
        a,b,bound = nodes[s]
        for j,x in zip(bound,key[0]):
            require(m[j] is None or m[j]==x,"backtrack")
            m[j] = x
        if a is not None:
            ka,kb = tables[s][key][1]
            todo.extend(((a,ka),(b,kb)))
    require(sum(x*w for x,w in zip(m,weight))==optimum, "cost mismatch")
    adj = [[] for _ in range(n)]
    serial = 0
    for (a,b),x in zip(edges,m):
        for _ in range(x):
            adj[a].append((serial,b))
            adj[b].append((serial,a))
            serial+=1
    require(all(v and len(v)%2==0 for v in adj),"degree")
    stack,used,out = [root],set(),[]
    while stack:
        v = stack[-1]
        if adj[v]:
            j,u = adj[v].pop()
            if j not in used:
                used.add(j)
                stack.append(u)
        else:
            out.append(stack.pop())
    require(len(used)==serial and out[0]==out[-1]==root,"Euler traversal")
    cycle = list(dict.fromkeys(out))+[root]
    length = lambda seq: sum(cost[a][b] for a,b in zip(seq,seq[1:]))
    require(len(cycle)==n+1 and length(out)==optimum and
            length(cycle)<=optimum and 3*optimum<=2*sum(weight), "tour bound")
    return dict(root=root, width=max(len(x[2]) for x in nodes.values()),
                tight=len(tight),quotients=dict(kinds), support_cost=optimum,
                half_copy_cost=Fraction(sum(weight),2), tour_cost=length(cycle),
                multiplicities=m,walk=out,tour=cycle)


def witness():
    lines = Path(__file__).with_name("instance.txt").read_text().splitlines()
    n,t = map(int,lines[0].split())
    assert len(lines)==1+t
    c = [[3*int(i!=j) for i in range(n)] for j in range(n)]
    edges = []
    for row in lines[1:]:
        a,b,m = map(int,row.split())
        edges.extend([(a,b)]*m)
        c[a][b] = c[b][a] = 3-m
    return n,edges,c


if __name__=="__main__":
    print(json.dumps(solve(*witness()),default=str,indent=2))
