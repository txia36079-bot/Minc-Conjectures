"""Exact spot checks for the C5 draft, using only the Python standard library."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, combinations
from math import factorial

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
def swaps(M):
    n=len(M)
    for u,v in combinations(range(n),2):
        for a in range(n):
            if M[u][a] and not M[v][a]:
                for b in range(n):
                    if M[v][b] and not M[u][b]:
                        N=list(M)
                        N[u],N[v]=(tuple((1-M[r][s]) if s in [a,b] else M[r][s] for s in range(n)) for r in (u,v))
                        yield tuple(N)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def mul(a,b):return tuple(x*b for x in a)
def defect(M):
    k = sum(M[0])
    lam = Q(k*(k-1),len(M)-1)
    return sum((dot(r,s)-lam)**2 for a,r in enumerate(M) for b,s in enumerate(M) if a!=b)
def solve(M,b):
    a=[list(row)+[x] for row,x in zip(M,b)]
    for j in range(len(a)):
        r=next(i for i in range(j,len(a)) if a[i][j])
        a[r],a[j]=a[j],a[r]
        a[j]=[x/a[j][j] for x in a[j]]
        for i in range(len(a)):
            if i!=j:a[i]=[x-a[i][j]*y for x,y in zip(a[i],a[j])]
    return tuple(v[-1] for v in a)

def columns(M,t):
    n=len(M); k=sum(M[0])
    B=[mul(r,Q(1,k)) for r in M]
    C=[tuple((1-t)/n+t*x for x in r) for r in B]
    S=[[dot(r,s) for s in zip(*C)] for r in zip(*C)]
    den=per(C)
    @lru_cache(None)
    def F(I,*args):
        assert len(I)==len(args)
        A=C[:]
        for i,y in zip(I,args): A[i]=y
        return per(A)/den
    def unit(c):return tuple(int(i==c) for i in range(n))
    counts=[0,0]
    for r in range(1, min(n-2,4)+1):
        I=tuple(range(r)); a=0; J=I[1:]; out=list(range(r,n))
        y=tuple(sub(B[i],B[(i+2)%n]) for i in J)
        z=sub(B[0],B[-1])
        w=solve([[int(i==j)-S[i][j]+Q(1,n) for j in range(n)] for i in range(n)],z)
        assert sum(w)==0
        ft=0
        for c in range(n):
            ec=unit(c)
            m=sum(C[s][c] for s in out)
            b=sum(C[s][c]**2 for s in out)
            T=(m-1)*F(J,*y)+(1-m*m-b)*F(I,ec,*y)
            T-=sum(C[s][c]*F(I,sub(C[s],C[a]),*y) for s in I)
            for h,v in enumerate(y):
                yy=y[:h]+y[h+1:]
                T-=v[c]*(m*F(J,ec,*yy)+sum(C[s][c]*F(I,ec,sub(C[s],C[a]),*yy) for s in out))
            for s,l in combinations(out,2):
                d=sub(C[s],C[l])
                T-=C[s][c]*C[l][c]*F(I+(s,l),ec,d,d,*y)
            assert F(I,ec,*y)==F(J,*y)+F(I,sub(S[c],C[a]),*y)+T
            counts[0]+=1
            ft+=w[c]*T
        assert F(I,z,*y)==ft
        counts[1]+=1
    return counts

def coefficients(M):
    # Compute per(U+tX)/per(U) using integer polynomials.
    n=len(M); k=sum(M[0])
    p=[0]*(n+1)
    for pi in permutations(range(n)):
        c=[1]
        for i,j in enumerate(pi):
            a=n*M[i][j]-k
            c=[k*v+a*w for v,w in zip(c+[0],[0]+c)]
        p=[j+v for j,v in zip(p,c)]
    expL=[Q(x,p[0]) for x in p]
    expW=[x*Q(factorial(n),factorial(n-i)*n**i) for i,x in enumerate(expL)]
    def Dlog(f):
        v=[Q(0)]
        for l in range(1,n+1):
            v.append(l*f[l]-sum(v[j]*f[l-j] for j in range(1,l)))
        return v
    Y=Dlog(expL); V=Dlog(expW)
    check=[Q(0)]*(n+1)
    # Use only degrees up to n-j when applying each inverse in equation (31).
    for j in range(1,n+1):
        K=[Q(1)]+[Q(0)]*(n-j)
        for s in range(j):
            z=[]
            for l,d in enumerate(K):
                z.append((n*d+sum(Y[i]*z[l-i] for i in range(1,l+1)))/(n-l-s))
            K=z
        for i,d in enumerate(K):check[i+j]+=d*V[j]
    assert check==Y
    return V

if __name__=='__main__':
    f=circulant(7,{0,1,3})
    sw=set(swaps(f))
    assert len(sw)==84 and per(f)==24 and defect(f)==0
    assert all(defect(m)==8 and per(m)==24 for m in sw)
    print('Fano switches:',len(sw),'permanent:',per(f),'defect E:',defect(min(sw)))
    counts=[0,0]; total=0
    for M in [circulant(5,{0,1}),circulant(6,{0,1,3}),f,circulant(7,{2,4,5,6})]:
        A=min(swaps(M))
        for B in (M,A):
            for t in (Q(1,3),Q(4,5)):
                counts=[a+b for a,b in zip(counts,columns(B,t))]
        V,W=coefficients(A),coefficients(M)
        assert V[:4]==W[:4]
        assert V[4]-W[4]==(defect(A)-defect(M))/sum(M[0])**4
        total+=2
    print('Equation (24):',counts[0],'Equation (25):',counts[1],'Equation (31) polynomial checks:',total,'fourth coefficient differences:',total//2)
