"""Exact finite checks for the C6 note. Python 3.10+, SymPy. No external data.
These examples check algebra, not the asymptotic estimates or minimality.
"""
from functools import cache
from math import factorial
from random import Random
from sympy import Matrix, Rational as rat, eye, ones, zeros
rng = Random(603244)


def per(C):
    """Permanent by subset dynamic programming, allowing signed rows."""
    data = {0: 1}
    for i in range(C.rows):
        temp = {}
        for m, a in data.items():
            for j in range(C.cols):
                bit = 1 << j
                if not (m & bit) and C[i, j]:
                    temp[m | bit] = temp.get(m | bit, 0) + a*C[i, j]
        data = temp
    return data.get((1 << C.rows)-1, 0)


def circulant(n, steps):
    return Matrix(n, n, lambda i, j: int((j-i) % n in steps))


def shifted_inverse(M):
    E = ones(M.rows)/M.rows
    return (eye(M.rows)-M+E).inv()-E


def check_redistribution(C, trials):
    n = C.rows
    den = per(C)
    rows = [C[i, :].T for i in range(n)]
    def F(indices, *vectors):
        assert len(indices) == len(vectors)
        T = C.copy()
        for i, v in zip(indices, vectors):
            T[i, :] = v.T
        return per(T)/den
    count = 0
    for q in range(3):
        for _ in range(trials):
            i, *J = rng.sample(range(n), q+1)
            I = [i]+J
            w = Matrix([rng.randrange(-7, 8) for _ in range(n)])
            Y = [Matrix([rng.randrange(-2, 3) for _ in range(n)]) for j in J]
            z = w-C.T*C*w
            mu = C*w
            d = [v.multiply_elementwise(w-ones(n, 1)*mu[l]) for l, v in enumerate(rows)]
            assert sum(d, zeros(n, 1)) == z and all(sum(t)==0 for t in d)
            lhs = F(I, z, *Y)
            rhs = 0
            for idx, j in enumerate(J):
                yj = Y[idx].multiply_elementwise(mu[j]*ones(n, 1)-w)
                rhs += F(J, *(Y[:idx]+[yj]+Y[idx+1:])) + F(I, d[j], *Y)
            for l in range(n):
                if l not in I:
                    rhs += F(I+[l], d[l], rows[l]-rows[i], *Y)
            assert lhs == rhs
            count += 1
    print("identity (15), dimension", n, "exact tests", count)


def counts(A):
    """Coefficients of the matching polynomial on the allowed rows/columns."""
    n = A.rows
    bits = [sum((1 << j) for j in range(n) if A[i, j]) for i in range(n)]
    @cache
    def dp(rows, used):
        if rows == 0:
            return (1,)
        bit = rows & -rows
        m = rows-bit
        out = [*dp(m, used), 0]
        cols = bits[bit.bit_length()-1] & ~used
        while cols:
            b = cols & -cols
            cols -= b
            for h, v in enumerate(dp(m, used | b)):
                out[h+1] += v
        return tuple(out)
    return dp


def check_lift(A, levels):
    n = A.rows
    k = sum(A[0, :])
    B = A/k
    old = [(i, j) for i in range(n) for j in range(n) if A[i, j]]
    D = zeros(2*n, len(old))
    for h, (i, j) in enumerate(old):
        D[i,h], D[n+j,h] = 1, -1
    M = eye(2*n)-D*D.T/k
    W = shifted_inverse(M)
    P = D.T*W*D/k
    assert P*P == P and P == P.T
    dp = counts(A)
    full = (1 << n)-1
    for ell in levels:
        p, d = rat(ell,n), n-ell
        mass = dp(full, 0)[ell]
        x = Matrix([rat(dp(full ^ (1 << i),1 << j)[ell-1],mass) for i,j in old])
        assert sum(x) == ell
        C = (p*B).row_join(ones(n,d)/n).col_join(
                 (ones(d,n)/n).row_join(zeros(d)))
        N = n+d
        assert C*ones(N,1) == C.T*ones(N,1) == ones(N,1)
        den = per(C)
        assert den == mass*factorial(d)**2*(p/k)**ell/rat(n)**(2*d)
        for h,(i,j) in enumerate(old):
            assert x[h] == C[i,j]*per(C.minor_submatrix(i,j))/den
        # Verify the exact cancellation on old zero-sum directions.
        R = C.T*C
        V = shifted_inverse(R)
        for c in range(n-1):
            z = eye(N)[:,c]-eye(N)[:,n-1]
            w = V*z
            mu = C*w
            assert all(t == 0 for t in list(w)[n:]) and sum(w)==0
            ds = [C[l,:].T.multiply_elementwise(w-mu[l]*ones(N,1)) for l in range(N)]
            assert sum(ds[l].dot(C[l,:]) for l in range(N)) == 0
        u = ones(len(old),1)/k
        tau = P*(u-x)
        assert D*tau == D*(u-x)
        assert sum(tau) == d
        for h in range(len(old)):
            w = W*D[:,h]
            assert tau[h] - (1-p)/k == (D.T*w).dot(p*u-x)/k
            for t in set(w):
                cut = [a for a in range(2*n) if w[a]>=t]
                flow = sum(M[a,b]*abs(w[a]-w[b]) for a in cut
                           for b in range(2*n) if b not in cut)
                assert 0 <= flow <= 1 and flow == sum(D[a,h] for a in cut)
        print("n k ell m_ell min_tau max_tau",n,k,ell,mass,min(tau),max(tau))


if __name__ == "__main__":
    A = circulant(7, [1,2,4])
    A[0,1], A[0,3], A[1,1], A[1,3] = 0,1,1,0
    B = A/3
    Q = circulant(7,[5])
    assert A.multiply_elementwise(Q) == zeros(7)
    check_redistribution(B, 4)
    check_redistribution((6*B+Q)/7, 5)
    check_redistribution((3*B+ones(7)/7)/4, 5)
    check_lift(A, [4,5,6,7])
    # C_16, n=k^3 for k=2. The two endpoints are 4 and 7.
    check_lift(circulant(8,[0,1]), [4,7])
    print("All exact checks passed.")
