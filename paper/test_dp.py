"""Regression tests for the cut hierarchy and boundary DP."""
from support_dp import cuts,solve,witness
from itertools import combinations,product
from fractions import Fraction
from random import Random

def brute(n,edges,cost):
    best=None
    for m in product(range(3),repeat=len(edges)):
        deg=[0]*n
        adj=[set() for _ in range(n)]
        val=0
        for (a,b),x in zip(edges,m):
            if x:
                adj[a].add(b)
                adj[b].add(a)
                deg[a]+=x
                deg[b]+=x
                val+=x*cost[a][b]
        if any(d%2 or not d for d in deg): continue
        seen={0}
        for _ in range(n):
            seen |= {b for a in seen for b in adj[a]}
        if len(seen)==n and (best is None or val<best):
            best=val
    return best

def test():
    if not __debug__: raise RuntimeError("turn on assertions")
    n,e,c=witness()
    t=cuts(n,e)
    assert len(t)==35
    for r in range(n):
        d=solve(n,e,c,r,known_cuts=t)
        assert d['width']==6 and d['quotients']==dict(K5=3,cycle3=11)
        assert d['support_cost']==d['tour_cost']==34 and d['half_copy_cost']==33
    print("Witness: all 22 roots, width 6, 3 K5 + 11 doubled triangles, costs 34, 34.")
    rng=Random(41)
    count=0
    for n in [3,4,5,5]:
        e=([(i,(i+1)%n) for i in range(n)]*2 if count<12
           else list(combinations(range(n),2)))
        t=cuts(n,e)
        for j in range(4):
            c=[[0]*n for _ in range(n)]
            for a,b in combinations(range(n),2):
                c[a][b]=c[b][a]=Fraction(rng.randint(10,20),7) if j else 0
            optimum=brute(n,e,c)
            for r in range(n):
                assert solve(n,e,c,r,known_cuts=t)['support_cost']==optimum
            count+=1
    print(f"Exhaustive multiplicity checks: {count} cases, all roots, zero and rational costs.")
    # Octahedron: only singleton four-cuts and an unsupported six-block quotient.
    edges=[(i,j) for i,j in combinations(range(6),2) if j-i!=3]
    try:
        solve(6,edges,[[int(i!=j) for i in range(6)] for j in range(6)])
    except ValueError as exc:
        assert "unsupported" in str(exc)
    else: raise AssertionError("accepted an unsupported quotient")
    # K4,4 is feasible and has no width-six binary refinement.
    edges=[(i,j) for i in range(4) for j in range(4,8)]
    assert len(cuts(8,edges)) == 8
    for size in (3,4):
        assert min(sum((i in s) != (j in s) for i,j in edges)
                   for s in combinations(range(8),size)) == 8
    try:
        solve(8,edges,[[int(i!=j) for i in range(8)] for j in range(8)])
    except ValueError as exc:
        assert "unsupported" in str(exc)
    else: raise AssertionError("accepted K4,4")
    print("Unsupported quotients rejected: octahedron and K4,4.")

if __name__=="__main__": test()
