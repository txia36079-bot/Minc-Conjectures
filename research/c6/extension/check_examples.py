"""Sanity tests only. These finite examples do not prove a general theorem."""
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations
from check_dense import envelope

def evaluator(M):
    n=len(M)
    full=(1<<n)-1
    @lru_cache(None)
    def f(rows,cols):
        if not rows:
            return 1
        a=(rows&-rows).bit_length()-1
        z=cols
        ans=0
        while z:
            b=(z&-z).bit_length()-1
            if M[a][b]:
                ans+=M[a][b]*f(rows^(1<<a),cols^(1<<b))
            z^=1<<b
        return ans
    def minor(rows=(),cols=()):
        return f(full^sum(1<<i for i in rows),full^sum(1<<i for i in cols))
    return minor

def cyclic(n,offsets):
    return [[int((j-i)%n in offsets) for j in range(n)] for i in range(n)]

def traces():
    u=[3,1,1]
    v=[3,0,2]
    for n in range(3,15):
        u.append(u[-1]+u[-3])
        v.append(v[-2]+v[-3])
        if n>=4:
            value=evaluator(cyclic(n,[0,1,3]))()
            assert value==2+u[n]+v[n] and (2**n)*value < 2*3**n
    assert evaluator(cyclic(9,[0,1,2]))()==78
    assert evaluator(cyclic(9,[0,1,3]))()==45

def dense_test(n,forbidden,num,den):
    r=len(forbidden)
    k=n-r
    A=cyclic(n,set(range(n))-set(forbidden))
    t=F(num,den)
    M=[[den*A[i][j]+num*(i==j) for j in range(n)] for i in range(n)]
    f=evaluator(M)
    P=f()
    d=k+t
    Lp=F(den*sum(f((i,),(i,)) for i in range(n)),P)-n/d
    Z,bound=envelope(r,n,t)
    g=max((Z+t-1)*bound,(Z+t-1)/bound)
    total=0
    for i in range(n):
        for j in range(n):
            if not A[j][i]:
                continue
            a=f((i,),(i,))-f((j,),(i,))
            total+=a
            assert a*k<=g*f((j,),(i,))
            if i==0:
                h={w:f((i,j),(i,w)) for w in range(n) if w!=i}
                c={w:M[j][w]-M[i][w] for w in h}
                assert a==sum(c[w]*h[w] for w in h)
                assert sum(c.values())==num-den
                for l in h:
                    for b in h:
                        if c[l]>0>c[b]:
                            assert (r-1)*(h[l]-h[b])<=Z*h[b]
    assert d*P*Lp==den*total and Lp<=n*g/(d*d)

def swaps():
    count=[0,0]
    n=8
    A=cyclic(n,[1,2,4])
    B=[[A[i][j]+(i==j) for j in range(n)] for i in range(n)]
    for kind,M in enumerate([A,B]):
        f=evaluator(M)
        for i,j in combinations(range(n),2):
            def H(a,b):
                return 0 if a==b else f((i,j),(a,b))
            if kind==0:
                pairs=[(a,b) for a in range(n) for b in range(n)
                       if A[i][a]>A[j][a] and A[j][b]>A[i][b]]
            else:
                pairs=[(i,j)] if A[i][j]==A[j][i]==0 else []
            for a,b in pairs:
                N=[row[:] for row in M]
                N[i][a],N[i][b],N[j][a],N[j][b]=0,1,1,0
                gain=sum((A[i][w]-A[j][w])*(H(w,a)-H(w,b)) for w in range(n))
                if kind==0:
                    gain+=2*H(a,b)
                assert evaluator(N)()-f()==gain
                count[kind]+=1
    assert min(count)>0
    return count

def fano():
    from itertools import permutations
    from collections import Counter
    n=7
    A=cyclic(n,[1,2,4])
    assert evaluator(A)()==24
    assert all(A[i][j]+A[j][i]==1 for i,j in combinations(range(n),2))
    outcomes=Counter()
    for q in permutations(range(n)):
        if any(A[i][q[i]] for i in range(n)):
            continue
        B=[[A[i][j]+(j==q[i]) for j in range(n)] for i in range(n)]
        outcomes[sum(a!=b for a,b in enumerate(q)),evaluator(B)()]+=1
    assert sum(outcomes.values())==144
    assert outcomes[0,144]==1 and outcomes[3,144]==14
    assert not any(t==2 or (t==3 and p!=144) for t,p in outcomes)
    return sorted(outcomes.items())

if __name__=='__main__':
    assert __debug__, 'Run without -O'
    traces()
    print('Cyclic transfer counts checked for n=4..14.')
    for num in [0,1,3,4,5]:
        dense_test(12,[0,2,5],num,5)
    print('Row and column bounds checked at five rational points on a 12 by 12 example.')
    print('Swap formula counts in (22) and (23):',swaps())
    print('Order 7: ((changed rows, permanent), frequency)',fano())
