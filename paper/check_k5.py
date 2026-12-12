"""Verify the expanded K5 table using only integer arithmetic (Python 3)."""
from itertools import combinations, product
from pathlib import Path

def check():
    if not __debug__:
        raise RuntimeError("do not disable assertions")
    seen=set()
    total=0
    edges=list(combinations(range(1,5),2))
    for line in Path(__file__).with_name("k5.txt").read_text().splitlines():
        key,d,*terms=line.split()
        d=int(d)
        key=tuple(map(int,key))
        assert key not in seen and d>0
        seen.add(key)
        count=[[0]*16 for _ in range(5)]
        use=[0]*6
        for term in terms:
            digits,weight=term.split("*")
            v=list(map(int,digits))
            w=int(weight)
            assert w>0 and len(v)==6 and max(v)<=2
            total+=1
            g=[[0]*5 for _ in range(5)]
            for i,(a,b) in enumerate(edges):
                use[i]+=v[i]*w
                g[a][b]=g[b][a]=v[i]
            reach={1}
            for _ in range(3):
                reach |= {j for i in reach for j in range(1,5) if g[i][j]}
            assert len(reach)==4
            for i in range(1,5):
                g[i][0]=g[0][i]=sum(g[i])%2
            for i,row in enumerate(g):
                mask=sum((e%2)<<j for j,e in enumerate(row[:i]+row[i+1:]))
                assert mask.bit_count()%2==0
                count[i][mask]+=w
        assert all(3*x<=2*d for x in use)
        for i,c in enumerate(count):
            assert sum(c)==d and c==c[::-1]
            mass=[2*c[j] for j in (3,5,6,0)]
            if i==0:
                assert [3*x for x in mass]==[d*a for a in ((1,1,1,0),(0,2,0,1),(2,0,0,1))[key[0]]]
            else:
                assert 3*(mass[key[i]]+mass[3])==d and 3*(min(mass[:3])+mass[3])>=d
    assert seen==set(product(range(3),repeat=5)) and total==2148
    print("K5: all 243 rows, 2148 positive terms, all exact checks passed.")

if __name__=='__main__':
    check()
