"""Exact spot checks for the Minc scope note, using only the Python standard library."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations


def per(M):
    dp = {0:1}
    for row in M:
        nx = {}
        for mask,a in dp.items():
            for j,b in enumerate(row):
                w = 1 << j
                if not mask & w and b:
                    nx[mask|w] = nx.get(mask|w,0) + a*b
        dp = nx
    return dp.get((1<<len(M))-1,0)

def circulant(n,s):
    return tuple(tuple(int((j-i)%n in s) for j in range(n)) for i in range(n))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def mul(a,b):return tuple(x*b for x in a)
def solve(M,b):
    a=[list(row)+[x] for row,x in zip(M,b)]
    for j in range(len(a)):
        r=next(i for i in range(j,len(a)) if a[i][j])
        a[r],a[j]=a[j],a[r]
        a[j]=[x/a[j][j] for x in a[j]]
        for i in range(len(a)):
            if i!=j:a[i]=[x-a[i][j]*y for x,y in zip(a[i],a[j])]
    return tuple(v[-1] for v in a)

def transpose(P):
    return tuple(zip(*P))
def product(A,B):
    return tuple(tuple(dot(r,c) for c in transpose(B)) for r in A)
def norm1(v):
    return sum(map(abs,v))
def D(P):
    return sum(norm1(sub(x,y)) for x,y in combinations(P,2))/len(P)
def sum_outer(P):
    n=len(P)
    Y=[sub(row,(Q(1,n),)*n) for row in P]
    YtY=product(transpose(Y),Y)
    pairs=[sub(x,y) for x,y in combinations(P,2)]
    assert [[v/n for v in r] for r in product(transpose(pairs),pairs)]==[list(r) for r in YtY]

def run(P,t):
    n=len(P)
    U=(Q(1,n),)*n
    Y=tuple(sub(r,U) for r in P)
    C=tuple(add(U,mul(r,t)) for r in Y)
    R=product(transpose(C),C)
    den=per(C)
    @lru_cache(None)
    def F(I,*args):
        assert len(I)==len(args)
        A=list(C)
        for i,w in zip(I,args):
            A[i]=w
        return per(A)/den
    def unit(c):return tuple(Q(i==c) for i in range(n))
    # Compare the sum of single row derivatives with the sum over row pairs.
    single=sum(F((i,),y) for i,y in enumerate(Y))
    pair=Q(0)
    for i,j in combinations(range(n),2):
        b=sub(P[i],P[j])
        pair+=F((i,j),b,b)
    assert single==-t*pair/n
    counts=[1,0,0]
    for I in ((0,),(1,),(0,1),(1,n-1)):
        a=I[0]
        J=I[1:]
        ys=tuple(sub(P[h],P[(h+1)%n]) for h in J)
        x=sub(P[a],P[(a+1)%n])
        W=solve([[int(i==j)-R[i][j]+Q(1,n) for j in range(n)] for i in range(n)],x)
        assert sum(W)==0
        total=Q(0)
        for c in range(n):
            ec=unit(c)
            out=[s for s in range(n) if s not in I]
            m=sum(C[s][c] for s in out)
            beta=sum(C[s][c]**2 for s in out)
            V=tuple(sum(C[s][c]*C[s][l] for s in out) for l in range(n))
            E=Q(0)
            for s,l in combinations(out,2):
                d=sub(C[s],C[l])
                E+=C[s][c]*C[l][c]*F(I+(s,l),ec,d,d,*ys)
            extra=(ys[0][c]*F(I,ec,V)) if ys else Q(0)
            assert F(I,V,*ys)==(m*m+beta)*F(I,ec,*ys)+extra+E
            T=(m-1)*F(J,*ys)+(1-m*m-beta)*F(I,ec,*ys)-extra-E
            T-=sum(C[s][c]*F(I,sub(C[s],C[a]),*ys) for s in I)
            assert F(I,ec,*ys)==F(J,*ys)+F(I,sub(R[c],C[a]),*ys)+T
            counts[1]+=1
            total+=W[c]*T
        assert F(I,x,*ys)==total
        counts[2]+=1
    return counts

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    G=tuple(tuple(int((i//3)==(j//3)) for j in range(6)) for i in range(6))
    A=list(circulant(6,{0,1,3}))
    A[0],A[1]=[tuple(1-x if j in (0,2) else x for j,x in enumerate(row)) for row in A[:2]]
    samples=[circulant(4,{0,1,2}),circulant(5,{0,1}),tuple(A),G]
    counts=[0,0,0]
    checks=0
    for M in samples:
        n=len(M);k=sum(M[0])
        B=tuple(mul(r,Q(1,k)) for r in M)
        Bt=transpose(B)
        assert all(sum(r)==1 for r in B+Bt)
        assert D(B)==D(Bt)==n-k
        for P in (B,product(B,Bt),product(Bt,B)):
            assert D(P)<=n-k
            sum_outer(P)
            checks+=1
            tt=(Q(0),Q(2,5),Q(9,10)) if M==G else (Q(0),Q(2,5),Q(1))
            for t in tt:
                counts=[i+j for i,j in zip(counts,run(P,t))]
    print('D(P) and the outer-product identity:',checks)
    print('(4):',counts[0],'; (7) and (9) each:',counts[1],'; (10):',counts[2])
