"""Check (11), (18) and the row-pair inner product formula over the rationals.
A minus sign additionally tests the corresponding deletion path."""
from fractions import Fraction as R
from itertools import combinations
from random import Random
from functools import lru_cache
rng=Random(60321)
n=7
unit=lambda j:tuple(int(i==j) for i in range(n))
def diff(a,b):return tuple(x-y for x,y in zip(a,b))
def vecmul(a,s):return tuple(s*x for x in a)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def perm(A):
    dp={0:1}
    for row in A:
        nx={}
        for m,a in dp.items():
            for i,c in enumerate(row):
                w=1<<i
                if c and not m&w:nx[m|w]=nx.get(m|w,0)+a*c
        dp=nx
    return dp.get((1<<n)-1,0)
def sample(k,sign):
    M=[[0]*n for i in range(n)]
    factors=[]
    for _ in range(max(k,k+sign)):
        while True:
            p=rng.sample(range(n),n)
            if all(not M[i][p[i]] for i in range(n)):break
        factors.append(p)
        for i,j in enumerate(p):M[i][j]=1
    Q=[unit(i) for i in factors[-1]]
    B=[vecmul(diff(x,y) if sign==1 else x,R(1,k)) for x,y in zip(M,Q)]
    D=[vecmul(diff(y,x),R(sign,k+sign)) for x,y in zip(B,Q)]
    C=[add(x,vecmul(y,R(2,5))) for x,y in zip(B,D)]
    return B,C,D
count=0
def check(B,C,D):
    global count
    den=perm(C)
    @lru_cache(None)
    def F(I,*args):
        assert len(I)==len(args)
        a=C[:]
        for i,v in zip(I,args):a[i]=v
        return perm(a)/den
    for q in range(3):
        J=tuple(range(q))
        free=list(range(q,n))
        Y=tuple(diff(B[2+j],B[4+j]) for j in J)
        d=sum(F(J+(i,),D[i],*Y) for i in free)
        s=sum(F(J+(i,j),diff(C[j],C[i]),diff(D[i],D[j]),*Y) for i,j in combinations(free,2))
        s-=sum(F(J+(i,),D[l],*Y) for i in free for l in J)
        assert s==d*len(free)
        count+=1
        i,j=q,q+1
        I=J+(i,j)
        out=list(range(q+2,n))
        ys=(diff(C[j],C[i]),)+Y
        for c in range(n):
            m=sum(C[t][c] for t in out)
            if not m:continue
            ec=unit(c)
            bar=tuple(sum(C[t][c]*C[t][a] for t in out)/m for a in range(n))
            lhs=F(I,bar,*ys)
            rhs=(m+sum(C[t][c]**2 for t in out)/m)*F(I,ec,*ys)
            rhs+=sum(y[c]*F(I,ec,bar,*ys[:r],*ys[r+1:]) for r,y in enumerate(ys))
            rem=sum(C[t][c]*C[l][c]*F(I+(l,t),ec,diff(C[t],C[l]),diff(C[t],C[l]),*ys) for t,l in combinations(out,2))
            assert lhs==rhs+rem/m
            count+=1
    assert sum(sum(u*v for u,v in zip(x,y)) for x,y in zip(C,D))*n==sum(sum(u*v for u,v in zip(diff(C[i],C[j]),diff(D[i],D[j]))) for i,j in combinations(range(n),2))
    count+=1
for s in (1,-1):
    for k in (3,4,5,6):
        check(*sample(k,s))
print('exact checks:',count)
