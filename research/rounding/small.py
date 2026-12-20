from itertools import permutations
from matching_counts import match_counts

c8=[[int((i-j)%4<2) for j in range(4)] for i in range(4)]
c44=[[int((i//2)==(j//2)) for j in range(4)] for i in range(4)]
for A,last in [(c8,2),(c44,4)]:
    print(match_counts(A))
    assert match_counts(A)==[1,8,20,16,last]
for a in range(100):
    assert match_counts([[a+x for x in row] for row in c44])[-1]-match_counts([[a+x for x in row] for row in c8])[-1]==2
def rows(k,caps):
    if len(caps)==1:
        if k<=caps[0]:yield (k,)
        return
    for j in range(max(0,k-sum(caps[1:])),min(caps[0],k)+1):
        for r in rows(k-j,caps[1:]):yield (j,)+r
def allmat(n,k):
    def recur(caps,mat):
        if len(mat)==n-1:
            yield mat+[caps]
            return
        for r in rows(k,caps):
            yield from recur(tuple(x-y for x,y in zip(caps,r)),mat+[r])
    yield from recur((k,)*n,[])
def compute(n,k):
    best=10**30
    count=0
    small=k//n
    large=(k+n-1)//n
    perm=list(permutations(range(n)))
    for A in allmat(n,k):
        if n==3:
            a,b,c=A
            p=sum(a[i]*b[j]*c[l] for i,j,l in perm)
        elif n==4:
            a,b,c,d=A
            p=sum(a[i]*b[j]*c[l]*d[m] for i,j,l,m in perm)
        count+=1
        if p<=best:
            if p<best:
                best=p
                mins=0
                bal=0
            mins+=1
            bal+=int(all(min(x)>=small and max(x)<=large for x in A))
    print(n,k,count,best,mins,bal,flush=True)
    assert bal > 0
    return count
print("n k matrices minper nummin balancedmin")
print("total:",sum(compute(n,k) for n,m in [(3,17),(4,8)] for k in range(n,m)))
