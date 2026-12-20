"""Exact tests for (1), (3), the signed swap in §6 and the Fano example.
Decimal checks for the finite sufficient conditions. Standard library only.
"""
from collections import Counter
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations


def per(rows):
    tab = {0: 1}
    for row in rows:
        nex = {}
        for mask, v in tab.items():
            for j, weight in enumerate(row):
                bit = 1 << j
                if weight and not mask & bit:
                    nex[mask | bit] = nex.get(mask | bit, 0) + v * weight
        tab = nex
    return tab.get((1 << len(rows)) - 1, 0)


def circulant(n, shifts):
    return [[int((j-i) % n in shifts) for j in range(n)] for i in range(n)]


def extend(A, q):
    return [[a + int(q[i] == j) for j, a in enumerate(row)] for i, row in enumerate(A)]


def pool_check(A, q, I):
    n = len(A)
    cols = tuple(q[i] for i in I)
    Z = [[1-a for a in row] for row in A]
    full = tuple(range(n))

    def sub(M, U, V):
        return per([[M[i][j] for j in V] for i in U])
    def rem(U, S):
        return tuple(i for i in U if i not in S)

    base = extend(A, q)
    for i in I:
        base[i][q[i]] -= 1
    table = Counter()
    for b in permutations(cols):
        if all(Z[i][j] for i, j in zip(I, b)):
            new = list(q)
            for i, j in zip(I, b):
                new[i] = j
            table[sum(j != q[i] for i, j in zip(I, b)), per(extend(A, new))] += 1
    count = sub(Z, I, cols)
    assert count == sum(table.values()) > 0
    direct = sum(p * w for (_, p), w in table.items())
    rhs = 0
    for h in range(len(I)+1):
        for S in combinations(I, h):
            for T in combinations(cols, h):
                pr = sub(Z, S, T) * sub(Z, rem(I, S), rem(cols, T))
                if pr:
                    rhs += pr * sub(base, rem(full, S), rem(full, T))
    assert direct == rhs
    print('pool', I, 'count', count, 'mean per', F(rhs, count))
    return table


def test_pool_and_swap():
    n = 7
    k = 3
    A = circulant(n, (1, 2, 4))
    assert per(A) == 24
    q = tuple(range(n))
    table = pool_check(A, q, q)
    hs = (0, 3, 4, 5, 6, 7)
    for p, counts in ((144, (1,14,0,42,7,24)), (148, (0,0,21,0,35,0))):
        assert tuple(table[h, p] for h in hs) == counts
        assert p * k**n < per(A)*(k+1)**n
    assert sum(table.values()) == 144
    pool_check(A, q, (0, 1, 2, 3, 5))
    pool_check(A, tuple((i+3) % n for i in q), (1, 2, 4, 5, 6))
    unit = lambda a: [int(i == a) for i in q]
    cnt = 0
    for i, j in combinations(q, 2):
        def H(x, y):
            C = A.copy()
            C[i], C[j] = x, y
            return per(C)
        x = [a-b for a, b in zip(A[i], A[j])]
        for a in [u for u in q if x[u] > 0]:
            for b in [u for u in q if x[u] < 0]:
                d = [s-t for s, t in zip(unit(a), unit(b))]
                gain = H([s-t for s,t in zip(A[i], d)], [s+t for s,t in zip(A[j], d)]) - per(A)
                assert gain == H(x, d) + 2*H(unit(a), unit(b)) >= 0
                cnt += 1
    print('signed swaps of exclusive columns', cnt)


def cycle_identity(n, shifts):
    G = [{} for _ in range(2*n)]
    edges = []
    for i, row in enumerate(circulant(n, shifts)):
        for j, a in enumerate(row):
            if a:
                w = 1 + (i*i+3*j+7*i*j+1) % 13
                G[i][n+j] = G[n+j][i] = w
                edges.append((i, n+j, w))
    allv = (1 << (2*n))-1

    @cache
    def Z(mask):
        if not mask:
            return 1
        v = (mask & -mask).bit_length()-1
        tail = mask ^ (1 << v)
        return Z(tail) + sum(w*Z(tail ^ (1 << u)) for u,w in G[v].items() if tail & (1 << u))

    for i, j, wij in edges:
        I, J = 1 << i, 1 << j
        a = wij * Z(allv ^ I ^ J)
        lhs = a*(Z(allv)-a) - wij*Z(allv^I)*Z(allv^J)
        def paths(v, used, wt):
            if v == j:
                return wt * wij * Z(allv ^ used)**2
            return sum(paths(u, used | (1<<u), wt*w) for u,w in G[v].items()
                       if not used & (1<<u) and (v,u) != (i,j))
        assert paths(i, I, 1) == lhs >= 0
    print('weighted cycle identity n', n, 'edges', len(edges), 'Z', Z(allv))


def finite_claims(k0, n0):
    # Decimal evaluations are illustrative only. §10a gives the exact inequalities.
    getcontext().prec = 65
    k, n = D(k0), D(n0)
    L = (1+n).ln()
    r = k*k + 3*k*L
    ps = k/(k+1)
    a, b = ((n*(ps + D(s)/(8*k))).to_integral_value()/n for s in (-1,1))
    def f(p):
        return (k-p)*(1-p/k).ln() + p*k.ln() - (1-p)*(1-p).ln()
    def lb(d):
        return (d-1)*(1-1/d).ln()
    def U(p):
        return n*f(p)+r*(k-p)/(1-p)+L+8*k*(1-p)
    gap = lb(k)-lb(k+1)
    margins = [n*f(ps)-L-U(p) for p in (a,b)]
    margins.append(n*gap-r*((k-b)/(1-b)-1)-2*L-8*k*(1-a))
    margins.append(n/(162*k*k)-6*k*k*r-2*L-8*k)
    margins.append(n*gap-2*L-8-64*k*k/n)
    assert a < ps < b < 1 and n >= 8*k and min(margins) > 0
    print('k',k0,'n',n0,'positive margins [left, right, (22), §10a, (28) with W=1]',
          ', '.join(format(v,'.6E') for v in margins))


if __name__ == '__main__':
    test_pool_and_swap()
    for n, shifts in ((3,(0,1)), (4,(1,2,3)), (5,(0,1,3,4)), (6,(0,1,4))):
        cycle_identity(n, shifts)
    for k in (2,3,5,10,100,1000):
        finite_claims(k,10**5*k**6)
