"""Exact partial-matching checks shared by the two fixed-seed samplers.

Keep the deleted row and column sets in canonical order when evaluating a
partition function. The path recursion still counts each ordered path.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial


def trial(n, k, r, *, rng, sparse):
    base = 3 if sparse else n
    A = [[int((j-i) % n < base) for j in range(n)] for i in range(n)]
    for _ in range(k - base):
        for i, j in enumerate(rng.sample(list(range(n)), n)):
            A[i][j] += 1
    p=F(r,n); d=n-r; s=1-p
    B=[[F(a,k) for a in row] for row in A]
    N=n+d
    L=[[p*a for a in row]+[F(1,n)]*d for row in B]+[[F(1,n)]*n+[F(0)]*d for _ in range(d)]
    @lru_cache(None)
    def pm(rs,cs):
        if not rs:return F(1)
        v=rs[0]
        return sum(L[v][i]*pm(rs[1:],cs[:j]+cs[j+1:]) for j,i in enumerate(cs) if L[v][i])
    R=tuple(range(N))
    norm=pm(R,R)
    def minor(r,c):
        if len(set(c))<len(c):return F(0)
        return pm(tuple(i for i in R if i not in r),tuple(i for i in R if i not in c))/norm
    def dot(x,y):return sum(i*j for i,j in zip(x,y))
    def mat(H,x):return [dot(row,x) for row in H]
    def diff(x,y,g=1):return [i-g*j for i,j in zip(x,y)]
    def q(H,x,y):return dot(x,mat(H,y))
    def out(g,H,t):return [[g[i]*g[j]-t*H[i][j]for j in R] for i in R]
    u,w=rng.sample(range(n),2);i,j=rng.sample(range(n),2)
    H=[[minor((u,w),(a,l))for l in R] for a in R]
    G=mat(H,L[w]);g=mat(H,L[u])
    t=dot(G,L[w]);D=out(G,H,t)
    assert dot(G,L[u])==1 and all(G[l]==minor((u,),(l,)) for l in R)
    def W(r,rr=(),cc=()):
        rows=tuple(t for t in range(n) if t not in rr)
        cols=tuple(t for t in range(n) if t not in cc)
        @lru_cache(None)
        def z(t,cs,l):
            if not l:return F(1)
            if len(rows)-t<l or len(cs)<l:return F(0)
            return z(t+1,cs,l)+sum(B[rows[t]][v]*z(t+1,cs[:h]+cs[h+1:],l-1)for h,v in enumerate(cs))
        return z(0,cols,r)
    full=W(r)
    assert norm==full*factorial(d)**2*p**r/F(n)**(2*d)
    if d:
        assert s*s*minor((u,n),(i,n))==W(r,(u,),(i,))/full
        assert dot(G,L[n])==(s+F(1,n))/p*W(r-1,(u,))/full
        assert q(H,L[n],L[n])/dot(G,L[n])==(s+F(2,n))/p*W(r-2,(u,w))/W(r-1,(u,))
    c=G[i]; h=H[i]
    K={a:[[minor((u,w,a),(i,x,y)) for y in R]for x in R]for a in R if a not in (u,w)}
    ha={a:dot(h,L[a])for a in K}
    for keep in (True,False):
        indices=[a for a in K if a<n or keep]
        S=sum(L[a][i]/ha[a] for a in indices)
        X=[sum(L[a][i]*L[a][l]/ha[a]**2 for a in indices)/S for l in R]
        for y in (L[u],[F(rng.randrange(-4,5),3)for _ in R]):
            P=dot(D[i],y)
            z=diff(y,L[w],(dot(G,y)-P/c)/t)
            assert not dot(h,z)
            E=sum(L[a][i]*q(out(h,K[a],ha[a]),z,X)/ha[a] for a in indices)
            star=0 if keep or not d else s*q(K[n],z,X)
            assert (dot(G,X)-L[w][i])*P/c==t*y[i]-L[w][i]*dot(G,y)+q(D,y,X)-t*E+t*star
            for a in indices:
                assert -ha[a]*q(K[a],z,z)*q(H,L[a],L[a])<=-3*ha[a]**2*q(H,z,z)
    zr=diff(A[u],A[w])+[0]*d
    assert p*p*q(D,zr,zr)==k*k*(1-t*dot(g,L[u]))
    for l in range(n):
        assert p*p*dot(D[l],zr)==k*p*(G[l]-t*g[l])
    e=F(3,2)
    @lru_cache(None)
    def fn(X=(), Y=()):return sum(e**v*W(v,X,Y) for v in range(n+1))
    val=fn()
    co=fn((u,),(i,))/val-fn((u,),())*fn((),(i,))/val**2
    def paths(x,rr,cc):
        if x>=n and x-n==i:return (fn(tuple(sorted(rr)),tuple(sorted(cc)))/val)**2
        if x<n:return sum(e*B[x][l]*paths(l+n,rr,cc+(l,))for l in range(n)if l not in cc and B[x][l])
        return sum(e*B[l][x-n]*paths(l,rr+(l,),cc)for l in range(n)if l not in rr and B[l][x-n])
    assert co==paths(u,(u,),())
