"""Exact spot checks for the C5 draft, using only the Python standard library."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import log1p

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

def tr(M):
    return sum(r[i] for i,r in enumerate(M))

def T(M):
    return list(zip(*M))

def prod(A,B):
    return [tuple(dot(x,y) for y in T(B)) for x in A]

def scale(A,c):
    return [mul(r,c) for r in A]

def plus(A,B):
    return [add(r,s) for r,s in zip(A,B)]

def kernels(A,t):
    """Independent left and right inverses, exact tests of (28), (35), (36)."""
    n=len(A)
    k=sum(A[0])
    u=Q(1,n)
    ik=Q(1,k)
    lam=Q(k*(k-1),n-1)
    a=(k-lam)*ik**2
    I=[tuple(Q(i==j) for j in range(n)) for i in range(n)]
    J=[(Q(1),)*n for _ in I]
    X=plus(scale(A,ik),scale(J,-u))
    C=plus(scale(J,u),scale(X,t))
    beta=u+t*t*(ik-u)
    assert all(dot(row,row)==beta for row in T(C))
    Z=prod(X,T(X))
    S=prod(T(X),X)
    Y=[solve(plus(I,scale(S,-t*t)),x) for x in X]
    Y=plus(Y,scale(I,0))
    assert all(sum(row)==0 for row in Y+T(Y))
    ZW=[solve(plus(I,scale(Z,-t*t)),z) for z in Z]
    direct=sum(dot(y,sub(c,mul(one,beta))) for y,c,one in zip(Y,C,J))
    paired=Q(0)
    wb={}
    for i,j in combinations(range(n),2):
        v=mul(sub(A[i],A[j]),ik)
        wb[i,j]=dot(v,solve(plus(I,scale(S,-t*t)),v))
    for c,cc in enumerate(T(C)):
        inner=t*t*sum(cc[i]*cc[j]*v for (i,j),v in wb.items())
        paired+=sum(y[c]*inner for y in Y)
    assert paired==0 and direct+paired==t*tr(ZW)
    M0=plus(scale(I,k-lam),scale(J,lam))
    D=plus(prod(A,T(A)),scale(M0,-1))
    Dp=plus(prod(T(A),A),scale(M0,-1))
    E=defect(A)
    assert E==tr(prod(D,D))==tr(prod(Dp,Dp))
    assert prod(D,A)==prod(A,Dp)
    assert (k-lam)*E+tr(prod(prod(D,D),D))==tr(prod(prod(prod(D,A),Dp),T(A)))
    if E and lam.denominator==1:
        assert k-lam<=E or (k-lam-E)**2<=E
    R=scale(D,ik); Rp=scale(Dp,ik)
    def star(U,V):return scale(prod(U,V),ik)
    assert star(A,T(A))==plus(plus(scale(I,a*k),scale(J,(1-a)*k*u)),R)
    assert star(star(T(A),R),A)==plus(scale(Rp,a),star(Rp,Rp))
    KY=scale(Y,k)
    assert KY==scale(plus(scale(X,k),scale(star(R,KY),t*t)),1/(1-t*t*a))

def branching(N=48):
    """Orders of normalized steps in Section 11 and least q of each transition.
    This is an overestimate of the reachable states, ignoring vanishing terms.
    """
    def edges(s,r):
        if s=='G':
            yield 'F',r-1,0,0,'close'
            yield 'F',r,1,0,'new'
        h=int(s=='G')
        yield 'F',r-1,1+h,1,'m-1'
        yield 'G',r,1+h,1,'beta'
        yield 'F',r,2+h,1,'old'
        if r>=2:
            yield 'G',r-1,h,1,'pair'
            yield 'G',r,1+h,1,'cross'
        yield 'G',r+2,1+h,0,'E'
    best={('F',1):0}
    small=[('F',1,0,())]
    ended=[]
    for step in range(1,N+1):
        new={}
        for (s,r),p in best.items():
            for ss,rr,c,q,tag in edges(s,r):
                if rr:
                    new[ss,rr]=min(new.get((ss,rr),10**6),p+c)
        best=new
        fresh=[]
        for s,r,q0,path in small:
            for ss,rr,c,q,tag in edges(s,r):
                if q+q0>1:continue
                if rr==0:
                    assert q+q0==1
                    ended.append(path+(tag,))
                elif (rr-int(ss=='G'))<=2*(1-q-q0):
                    fresh.append((ss,rr,q+q0,path+(tag,)))
        small=fresh
    assert sorted(ended)==sorted([('m-1',),('beta','close'),('E','close','pair','close')])
    assert min(best.values())*3>=N-1
    print('Depth',N,'minimum exponent of e in remaining normalized weights:',min(best.values()))
    print('Completed q=1 paths (before splitting coefficients):',ended)

def intper(M):
    # Subset dynamic programming, only adding available columns.
    masks=[sum(v<<i for i,v in enumerate(row)) for row in M]
    dp={0:1}
    for row in masks:
        nx={}
        for used,a in dp.items():
            left=row & ~used
            while left:
                w=left & -left
                left-=w
                nx[used+w]=nx.get(used+w,0)+a
        dp=nx
    return dp.get((1<<len(M))-1,0)

def examples():
    print(' n   k   lambda   E   per(H)   per(switched)   actual / leading term in (41)')
    for n,ds in [(7,[0,1,3]),(11,[i*i%11 for i in range(1,11)]),(13,[0,1,3,9]),
                 (19,[i*i%19 for i in range(1,19)]),(21,[0,1,4,14,16])]:
        for use_complement in [False,True]:
            H=circulant(n,(set(range(n))-set(ds)) if use_complement else set(ds))
            assert defect(H)==0
            k=sum(H[0]); lam=Q(k*(k-1),n-1)
            M=next(swaps(H))
            E=defect(M)
            assert E==8*(k-lam-1)
            d=intper(H); b=intper(M)
            if n<=13:assert per(H)==d and per(M)==b
            print(n,k,lam,E,d,b,f'{log1p((b-d)/d)*4*k**4/float(E):.6f}')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    f=circulant(7,{0,1,3})
    sw=set(swaps(f))
    assert len(sw)==84 and per(f)==24 and defect(f)==0
    assert all(defect(m)==8 and per(m)==24 for m in sw)
    print('Fano switches:',len(sw),'permanent:',per(f),'defect E:',defect(min(sw)))
    counts=[0,0]; total=0
    for M in [circulant(5,{0,1}),circulant(6,{0,1,3}),f,circulant(7,{2,4,5,6})]:
        for A in (M,min(swaps(M))):
            for t in (Q(0),Q(1,3),Q(4,5),Q(1)):
                counts=[a+b for a,b in zip(counts,columns(A,t))]
                kernels(A,t)
                total+=1
    print('Equation (24):',counts[0],'Equation (25):',counts[1])
    print('Equation (28), trace, convolution and resolvent identities:',total,'sets')
    branching()
    examples()
