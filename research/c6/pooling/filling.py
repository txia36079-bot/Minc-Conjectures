"""Compute uniform l-matching coverage probabilities exactly on a connected graph.
Try additive nonnegative completion on the original edge set (§14).
"""
from fractions import Fraction as R
from functools import cache
from check import circulant
from assignment import inverse


def counts(A):
    n = len(A)
    bits = [sum(v << j for j,v in enumerate(r)) for r in A]
    @cache
    def sub(i, used):
        if i == n:
            return (1,)
        coeff = list(sub(i+1,used)) + [0]
        free = bits[i] & ~used
        while free:
            bit = free & -free
            free ^= bit
            for l,v in enumerate(sub(i+1,used | bit)):
                coeff[l+1] += v
        return tuple(coeff)
    full = sub(0,0)
    right = [sub(0,1<<j) for j in range(n)]
    sub.cache_clear()
    return full,right


def audit(A):
    n = len(A)
    k = sum(A[0])
    ct,right = counts(A)
    ct2,left = counts(list(zip(*A)))
    assert ct == ct2
    # Oriented Laplacian with last right vertex grounded.
    L = [[0]*(2*n) for _ in range(2*n)]
    edges = []
    for i,row in enumerate(A):
        for j,w in enumerate(row):
            if w:
                L[i][i] += 1
                L[j+n][j+n] += 1
                L[i][j+n] = L[j+n][i] = -1
                edges.append((i,j+n))
    M = inverse([[R(v) for v in row[:-1]] for row in L[:-1]])
    print('A', '/'.join(''.join(map(str,r)) for r in A))
    for l in range(n):
        a = [R(coeff[l], ct[l]) for coeff in left+right]
        rhs = a[:n] + [-r for r in a[n:-1]]
        h = [sum(x*y for x,y in zip(r,rhs)) for r in M] + [R(0)]
        t = {(i,j):h[i]-h[j] for i,j in edges}
        assert all(sum(v for e,v in t.items() if i in e) == a[i] for i in range(2*n))
        assert min(t.values()) >= 0
        print('l',l,'m_l',ct[l],'holes',min(a),'to',max(a),'min t',min(t.values()),
              'min t / mean t', min(t.values())*n*k/(n-l))


if __name__ == '__main__':
    A = circulant(7,[1,2,4])
    A[0][1],A[0][3],A[1][1],A[1][3] = 0,1,1,0
    audit(A)
