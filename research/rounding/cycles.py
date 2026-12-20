from math import factorial
from matching_counts import match_counts
def part(n,b=2):
    if n==0:
        yield ()
        return
    for c in range(b,n+1):
        for t in part(n-c,c):
            yield (c,)+t
def prod(p,q):
    out=[0]*(len(p)+len(q)-1)
    for i,v in enumerate(p):
        for j,w in enumerate(q):
            out[i+j]+=v*w
    return out
def poly(n):
    p,q=[2],[1]
    for j in range(2*n):
        assert len(q) in (len(p),len(p)+1)
        p,q=q,[q[0]]+[p[i-1]+(q[i] if i<len(q) else 0) for i in range(1,len(p)+1)]
    return p
def polylist(L):
    p=[1]
    for x in L:p=prod(p,poly(x))
    return p
def bias(L,a,sgn):
    p=polylist(L)
    n=sum(L)
    return sum(factorial(n-j)*a**(n-j)*sgn**j*v for j,v in enumerate(p))
def writeA(L,a,sgn):
    n=sum(L)
    A=[[a for i in range(n)] for x in range(n)]
    b=0
    for c in L:
        for j in range(c):
            A[b+j][b+j]+=sgn
            A[b+j][b+(j+1)%c]+=sgn
        b+=c
    return A
count=0
for n in range(5,31):
    for a,sgn in [(0,1),(1,1),(2,1),(1,-1),(2,-1),(3,-1),(7,-1)]:
        ans={}
        for L in part(n):
            count+=1
            val=bias(L,a,sgn)
            if n<=9:
                assert val==match_counts(writeA(L,a,sgn))[-1],(L,a,sgn)
            if len(L)>=2:
                b,c,*S=L
                reduced=bias((c-b,)+tuple(S),a,sgn)
                assert val-bias(tuple(S)+(b+c,),a,sgn)==reduced
            ans[L]=val
        candidates={L for L,v in ans.items() if v==min(ans.values())}
        wanted={(n,)}
        if sgn==-1:
            if a==1 and n%2:wanted={(n//2,n//2+1)}
            if a==1 and not n%2:wanted.add((n//2-1,n//2+1))
            if a==2 and n%2:wanted.add((n//2,n//2+1))
        if n==6 and (a,sgn)==(1,-1):wanted.add((2,2,2))
        assert candidates==wanted,(n,a,sgn,candidates,wanted)
        if n in (7,8):print(n,a,sgn,candidates)
print('cases checked',count)
