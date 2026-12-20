from random import Random
from itertools import product
from collections import Counter
rng=Random(2408)
def matrix(n,k):
    a=[[0]*n for _ in range(n)]
    p=list(range(n))
    for r in range(k):
        if not r or rng.random()>.2: rng.shuffle(p)
        for i,j in enumerate(p): a[i][j]+=1
    return a
def count(a,s,fr=(),fc=()):
    if not s:return 1
    d={0:1}
    for i,row in enumerate(a):
        if i in fr:continue
        out=dict(d)
        for j,t in enumerate(row):
            if j in fc or not t:continue
            m=1<<j
            for mask,v in d.items():
                if not(mask&m) and mask.bit_count()<s:
                    out[mask|m]=out.get(mask|m,0)+v*t
        d=out
    return sum(x for k,x in d.items() if k.bit_count()==s)
def test(a,k,r,check=True):
    n=len(a)
    M=max(map(max,a))
    if M<2: return
    u,i=rng.choice([(u,i) for u,i in product(range(n),repeat=2) if a[u][i]==M])
    s=rng.choice([s for s in range(n) if not a[s][i]])
    j=rng.choice([j for j in range(n) if a[u][j]<a[s][j]])
    b=[row[:] for row in a]
    b[u][i]-=1;b[u][j]+=1;b[s][i]+=1;b[s][j]-=1
    d=count(b,r)-count(a,r)
    z=count(a,r-2,(u,s),(i,j))
    if check:
        rem=sum((a[t][i]-a[t][j])*(a[u][l]-a[s][l])*count(a,r-3,(u,s,t),(i,j,l))
            for t in range(n) for l in range(n)
            if t!=u and t!=s and l!=i and l!=j and a[t][i]!=a[t][j] and a[u][l]!=a[s][l]) if r>=3 else 0
        assert d==(2-M+a[u][j]-a[s][j])*z-rem
        checks["id"]+=1
    if 7*r<=n+12:
        assert 20*d<=-3*(M-1)*z<0
        checks["bound"]+=1
    checks['total']+=1
checks=Counter()
for n in range(2,10):
 for k in range(2,n+1):
    for _ in range(5):
        a=matrix(n,k)
        for r in range(2,n+1):
            test(a,k,r)
print(checks,flush=True)
for n,r in ((9,3),(10,3),(16,4),(23,5)):
 for k in (2,3,5,n//2,n):
    test(matrix(n,k),k,r,n<21)
print(checks,flush=True)
