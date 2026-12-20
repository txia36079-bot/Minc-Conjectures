"""Exact finite inequalities accompanying the redistribution argument. Python 3.9+."""
from fractions import Fraction as F

def envelope(r, n, t):
    k = n-r
    s0 = n-2*r-1
    D = {s0: (r-t)/(1+2*t)}
    for s in range(s0-1, 1, -1):
        D[s] = min((r-t)/(n-s-2*r+2*t),
                   (s+(r-t)*D[s+1])/(k+t-s))
    z1 = (r-1)*(r-1-t)*D[3]/(k-1)
    z2 = ((r-1)*(1+D[3])/((k-2)*(k-1))
          *((r-1-t)*(1+(r-1)*D[4])+t*(1-t)))
    return min(z1,z2), 1+D[2]

def finite(r, n, q=32):
    total, worst = 0, -10
    for i in range(q):
        z, b = envelope(r, n, F(i,q))
        u = z - 1 + F(i+1,q)
        total += max(u/b, u*b)
        worst = max(total, worst)
    return total/q, worst

if __name__ == '__main__':
    assert __debug__, 'Run without -O'
    for r in range(3, 60):
        if r <= 9:
            gap, worst = finite(r, 4*r)
            assert worst < 0 and gap < -F(5,1000)
            print(r, 'mean, worst prefix < or =', -(-gap*1000000//1), -(-worst*1000000//1), 'in millionths')
        else:
            z, b = envelope(r, 4*r, F(0))
            assert z*(1+b)<F(999,1000)
    print('r=10..59 checked.')
    assert (1+F(5,120))*F(42,90)*(2+F(2,60)) < 1
    for s in (2,3,4):
        assert F(2*s,3)+F(4,9)+F(2,5)**(30-s)*F(122,3) < {2:2,3:F(5,2),4:F(16,5)}[s]
    # Wanless, 2007, Tables 1 and 2. Pairs (min k, max k+1) in order of n.
    data = {1:[(1,2),(2,6)],
            2:[(1,2),(2,9),(12,44),(80,265),(578,1854)],
            3:[(1,4),(2,13),(17,82),(144,580),(1249,4752),(12000,43424),
               (126117,440192),(1441788,4893072)],
            4:[(1,4),(2,36),(24,148),(248,1313),(2681,12108),(30240,127044),(364503,1448640)]}
    for r, values in data.items():
        for k,(a,b) in enumerate(values,1):
            n = k+r
            if (n,k)==(6,2):
                continue
            assert k**n*b < (k+1)**n*a, (n,k)
    print('Tabulated comparisons checked.')
