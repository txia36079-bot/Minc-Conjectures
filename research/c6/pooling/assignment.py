"""Select a support-constrained Q as in §13 using exact fractions.
The selection step is cubic in arithmetic operations. Permanent checks are
exponential in n and are done only for the small examples in main().
"""
from fractions import Fraction as R
from check import per, extend, circulant


def inverse(matrix):
    n = len(matrix)
    aug = [list(row) + [R(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if aug[i][j]), None)
        if pivot is None:
            raise ValueError("Zero spectral gap")
        aug[j], aug[pivot] = aug[pivot], aug[j]
        aug[j] = [v/aug[j][j] for v in aug[j]]
        for i in range(n):
            if i != j and aug[i][j]:
                aug[i] = [a - aug[i][j]*b for a, b in zip(aug[i], aug[j])]
    return [row[n:] for row in aug]


def hungarian(cost):
    """Square minimum-cost assignment. None denotes a forbidden cell."""
    n = len(cost)
    u, v, p, prev = ([0]*(n+1) for _ in range(4))
    for i in range(1, n+1):
        p[0] = i
        j = 0
        visited = set()
        slack = [None]*(n+1)
        while p[j] != 0:
            visited.add(j)
            a = p[j]
            delta = dest = None
            for b in range(1,n+1):
                if b in visited:
                    continue
                c = cost[a-1][b-1]
                if c is not None:
                    s = c-u[a]-v[b]
                    if slack[b] is None or s < slack[b]:
                        slack[b] = s
                        prev[b] = j
                if slack[b] is not None and (delta is None or slack[b] < delta):
                    delta, dest = slack[b], b
            if not dest:
                raise ValueError("No perfect matching")
            for b in range(n+1):
                if b in visited:
                    u[p[b]] += delta
                    v[b] -= delta
                elif slack[b] is not None:
                    slack[b] -= delta
            j = dest
        while j:
            p[j] = p[prev[j]]
            j = prev[j]
    q = [-1]*n
    for b in range(1,n+1):
        q[p[b]-1] = b-1
    # Verify primal/dual equality and feasibility on allowed edges.
    assert sorted(q) == list(range(n))
    for i,row in enumerate(cost):
        assert cost[i][q[i]] == u[i+1] + v[q[i]+1]
        assert all(c is None or c >= u[i+1]+v[j+1] for j, c in enumerate(row))
    return q


def select(A):
    n = len(A)
    k = sum(A[0])
    assert 0 < k < n
    assert all(len(r) == n and set(r) <= {0,1} and sum(r) == k for r in A)
    assert all(sum(c) == k for c in zip(*A))
    X = [[R(a,k)-R(1,n) for a in row] for row in A]
    cols = list(zip(*X))
    K = inverse([[R(i == j) - sum(a*b for a,b in zip(c,d))
                  for j,d in enumerate(cols)] for i,c in enumerate(cols)])
    W = [[sum(a*b for a,b in zip(r,c)) for c in zip(*K)] for r in X]
    q = hungarian([[None if a else z for a,z in zip(r,w)] for r,w in zip(A,W)])
    assert all(A[i][j] == 0 for i,j in enumerate(q))
    d = sum(W[i][j] for i,j in enumerate(q)) - sum(z*R(a,k) for w,r in zip(W,A) for z,a in zip(w,r))
    assert d <= -R(n,k)
    return tuple(q), d


def main():
    for n, shifts in [(7,[1,2,4]),(9,[0,1,3]),(12,[0,1,4,7]),(16,[0,1,4,6])]:
        for flip in [0,1]:
            A = circulant(n, shifts)
            if flip:
                a = next(j for j in range(n) if A[0][j] and not A[1][j])
                b = next(j for j in range(n) if A[1][j] and not A[0][j])
                A[0][a], A[0][b], A[1][a], A[1][b] = 0,1,1,0
            k = len(shifts)
            q, linear = select(A)
            old, new = per(A), per(extend(A, q))
            ratio = R(new*k**n, old*(k+1)**n)
            print('n',n,'k',k,'flip',flip,'per',old,'->',new,'ratio',ratio,
                  'linear',linear,'q',q)
            assert ratio < 1


if __name__ == '__main__':
    main()
