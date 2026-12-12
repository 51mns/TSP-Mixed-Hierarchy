#!/usr/bin/env python3
"""Exact 22-vertex mixed hierarchy scope witness, derived from the two-trail K5 substitution family.
No dependency on Lean, writer graph generator, or solver; rooted cuts counted from edge multiplicities.
"""
from collections import Counter, defaultdict
from itertools import combinations
from fractions import Fraction
import json

def pairs(seq):
    return [tuple(sorted((seq[i],seq[(i+1)%len(seq)]))) for i in range(len(seq))]

def expand(trails, v, first):
    a,b,c,d=range(first,first+4)
    replacement=iter(([a,c,b],[c,d,a,b,d]))
    n=0; result=[]
    for trail in trails:
        row=[]
        for u in trail:
            if u==v:
                row.extend(next(replacement)); n+=1
            else: row.append(u)
        result.append(row)
    assert n==2
    return result

def make_instance():
    trails=[[0,1,2,3,4],[0,2,4,1,3]]
    assert len(set(pairs(trails[0])+pairs(trails[1])))==10
    trails=expand(trails,0,5)
    trails=expand(trails,5,9)
    assert all(len(t)%2==1 for t in trails)
    ce=[e for t in trails for e in pairs(t)]
    assert len(ce)==len(set(ce)) and all(u!=v for u,v in ce)
    visits=defaultdict(list); cycles=[]; v=0
    for trail in trails:
        cyc=[]
        for core in trail:
            cyc.append(v); visits[core].append(v); v+=1
        cycles.append(cyc)
    assert v==22 and len(visits)==11 and all(len(x)==2 for x in visits.values())
    matching={tuple(sorted(x)) for x in visits.values()}
    cycle_edges={e for cyc in cycles for e in pairs(cyc)}
    assert len(cycle_edges)==v and not (matching & cycle_edges)
    mult=Counter({e:2 for e in matching}); mult.update(cycle_edges)
    return v,trails,cycles,matching,cycle_edges,mult

def verify(n,trails,cycles,M,C,edges):
    full=(1<<n)-1
    assert all(0<=u<v<n for u,v in edges)
    assert all(m in (1,2) for m in edges.values())
    deg=[0]*n; adj=[0]*n; doubled=[0]*n
    for (u,v),m in edges.items():
        deg[u]+=m;deg[v]+=m
        adj[u]|=1<<v;adj[v]|=1<<u
        if m==2:doubled[u]|=1<<v;doubled[v]|=1<<u
    assert deg==[4]*n
    # root n-1; every nontrivial unoriented cut occurs exactly once.
    cut=bytearray(1<<(n-1))
    tight=[]; mincut=4
    for mask in range(1,len(cut)):
        low=mask&-mask; v=low.bit_length()-1; rest=mask^low
        cut[mask]=cut[rest]+4-2*((adj[v]&rest).bit_count()+(doubled[v]&rest).bit_count())
        if cut[mask]<mincut:mincut=cut[mask]
        if cut[mask]==4:tight.append(mask)
    assert mincut==4
    # Independent direct edge scan for all tight cuts.
    for mask in tight:
        assert sum(m for (u,v),m in edges.items() if ((mask>>u)^(mask>>v))&1)==4
    # For every root, orient tight cuts away from root, determine critical sets
    # (no crossing tight cut), reconstruct maximal proper children + exterior.
    byroot=[]
    for root in range(n):
        ts=[full^s if (s>>root)&1 else s for s in tight]
        crit=[s for s in ts if all(not ((s&t) and (s&~t) and (t&~s)) for t in ts)]
        assert len(crit)==len(ts)==35
        k5=tri=0; quotients=[]
        for s in crit:
            if s.bit_count()==1:continue
            proper=[t for t in crit if t!=s and t&s==t]
            ch=[t for t in proper if not any(t!=u and t&u==t for u in proper)]
            blocks=[full^s]+ch
            assert sum(t.bit_count() for t in blocks)==n
            assert all(not (a&b) for a,b in combinations(blocks,2))
            links=[sum(m for (u,v),m in edges.items() if ((a>>u)&1 and (b>>v)&1) or ((a>>v)&1 and (b>>u)&1)) for a,b in combinations(blocks,2)]
            if len(blocks)==5 and links==[1]*10:k5+=1; typ="K5"
            elif len(blocks)==3 and links==[2]*3:tri+=1; typ="doubled_triangle"
            else:raise AssertionError((root,s,blocks,links))
            quotients.append({"cluster":s,"blocks":blocks,"type":typ})
        assert (k5,tri)==(3,11)
        byroot.append({"root":root,"K5":k5,"doubled_triangle":tri,"critical":len(crit),"quotients":quotients})
    # Exact metric: matching edges 1, cycle edges 2, others 3. All triangles.
    assert len(M)==n//2 and len(C)==n
    assert len({v for e in M for v in e})==n
    def cost(u,v):
        if u==v:return 0
        e=tuple(sorted((u,v)))
        return 1 if e in M else 2 if e in C else 3
    assert all(cost(u,w)<=cost(u,v)+cost(v,w) for u in range(n) for v in range(n) for w in range(n))
    x={e:Fraction(m,2) for e,m in edges.items()}
    objective=sum(cost(*e)*z for e,z in x.items())
    assert objective==Fraction(3*n,2)
    # Analytic LP lower bound & uniqueness: degree => sum x=n.
    # 2-vertex subtour cuts => x_e<=1. Cost=2n-x(M)+x(non-support)>=3n/2.
    # Equality fixes matching x=1, off-support x=0. Odd-cycle degree equations force x=1/2.
    assert all(len(c)%2 for c in cycles)
    assert set().union(*(set(c) for c in cycles))==set(range(n))
    assert sum(len(c) for c in cycles)==n
    assert len(edges)>n+8
    return {"vertices":n,"support_edges":len(edges),"edge_ids":sum(edges.values()),"cycle_lengths":[len(c) for c in cycles],"rooted_cuts_checked":len(cut)-1,"mincut":mincut,"tight_cuts_per_root":len(tight),"K5_per_root":3,"doubled_triangle_per_root":11,"HK":str(objective),"unique_optimum_reason":"degree, matching upper bound, odd-cycle equations; see REPORT.md","roots":byroot,"core_trails":trails,"cycles":cycles,"matching":sorted(M),"edge_multiplicities":[[u,v,m] for (u,v),m in sorted(edges.items())]}

if __name__=="__main__":
    out=verify(*make_instance())
    print(json.dumps(out,indent=2))
