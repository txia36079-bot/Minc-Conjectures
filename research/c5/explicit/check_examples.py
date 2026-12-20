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
    # Use only degrees up to n-j when applying each inverse in the recursion of Section 18.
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
    print('Column expansion (23) with F added back:',counts[0],'Equation (24):',counts[1],'Section 18 polynomial checks:',total,'fourth coefficient differences:',total//2)

# Extra checks for the quantitative note. All calculations below use
# normalized rows B and unnormalized standard coordinate vectors.
def mixed(M):
    n=len(M)
    k=sum(M[0])
    B=tuple(mul(row,Q(1,k)) for row in M)
    den=per(B)
    def unit(j):return tuple(Q(int(i==j)) for i in range(n))
    @lru_cache(None)
    def F(I,*args):
        assert len(I)==len(args)
        A=list(B)
        for t,x in zip(I,args):A[t]=x
        return per(A)/den
    v,w=0,1
    p=tuple(F((v,),unit(j)) for j in range(n))
    d=tuple(dot(p,x) for x in B)
    assert min(d)>0
    X=[mul(B[t],1/d[t]) for t in range(n)]
    C=X[w]
    qt=[sub(x,C) for x in X]
    z=sub(B[v],B[w])
    def P(I,*args):
        fac=d[w]
        for t in I:fac*=d[t]
        return fac*F((v,w)+I,*args)
    def G(x,y):return dot(p,x)*dot(p,y)-P((),x,y)
    assert all(G(z,unit(j))==p[j]-d[w]*F((w,),unit(j)) for j in range(n))
    assert G(z,z)==1-d[w]*F((w,),B[v])
    num=0
    Gamma=[]
    for j in range(n):
        mu=[r[j] for r in X]
        Gamma.append(p[j]/(sum(mu)-mu[v]))
        for I in ((),(2,),(2,3)):
            omit=(v,w)+I
            D=(qt[0],qt[-1],unit((j+2)%n))[:len(I)+1]
            L=sum(mu)-mu[v]-sum(mu[t] for t in I)
            a=P(I,C,*D)-sum(x[j]*P(I,unit(j),C,*(D[:h]+D[h+1:])) for h,x in enumerate(D))
            a+=sum(mu[t]*P(I+(t,),unit(j),qt[t],*D) for t in range(n) if t not in omit)
            assert L*P(I,unit(j),*D)==a
            num+=1
    def diag(x):return tuple(r*u for r,u in zip(x,Gamma))
    @lru_cache(None)
    def U(x):
        r=diag(x)
        return tuple(sum(a[j]*dot(a,r) for a in X) for j in range(n))
    def rho(x,y): return G(sub(x,U(x)),y)-dot(diag(x),y)
    def energy(x,y):return G(U(x),U(y))+dot(diag(x),U(y))
    assert energy(z,z)==G(z,z)-dot(diag(z),z)-rho(z,z)-rho(z,U(z))
    for j in range(n):
        V=sub(unit(j),B[-1])
        assert G(V,z)-dot(diag(V),z)==rho(V,z)+energy(z,V)+rho(z,U(V))
    return num,n

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    ns=nv=0
    for M in [circulant(5,{0,1,2}),circulant(6,{0,1,3}),f,circulant(7,{2,4,5,6})]:
        for A in (M,min(swaps(M))):
            u,v=mixed(A)
            ns+=u
            nv+=v
    print('Extra mixed column (5):',ns,'energy identities: 8, mixed identities:',nv)
