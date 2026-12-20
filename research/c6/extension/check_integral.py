"""Rational bounds for the matching-polynomial integral. Use Python 3.9+.
All inequality checks use integers or fractions. The data are trial coefficients.
A decimal logarithm only suggests a rational number, verified by powering.
"""
from fractions import Fraction as F
from math import comb, factorial, isqrt
from decimal import Decimal, localcontext
from pathlib import Path
from functools import lru_cache
import sys
B, W, P = 10**11, 10**86, 60
T, S, STEP, END = 2048, 4096, 1024, 96
DATA = Path(__file__).resolve().parent

def ceildiv(a,b):
    return -(-a//b)

def exp_bound(x, up):
    # (1+x/N)^N <= exp(x) <= (1-x/N)^(-N)
    m, d = x.numerator, x.denominator << P
    assert abs(m)<d
    if up:
        y=ceildiv(W*d,d-m)
        for _ in range(P):
            y=ceildiv(y*y,W)
    else:
        y=W*(d+m)//d
        for _ in range(P):
            y=y*y//W
    return y

def log_upper(p,q):
    with localcontext() as ctx:
        ctx.prec=50
        a=int((Decimal(p)/q).ln()*B)+2
    assert exp_bound(F(a,B),False)*q>=W*p
    return a

def laguerre(r):
    return [(-1)**i * comb(r,i)**2 * factorial(i) for i in range(r+1)]

def moments(r,d):
    t=[1]
    for k in range(1,d+1):
        t.append(r*sum(comb(2*j,j)//(j+1)*(r-1)**j*t[k-j-1] for j in range(k)))
    c=laguerre(r)+[0]*d
    p=[r]
    for k in range(1,d+1):
        p.append(-k*c[k]-sum(c[i]*p[k-i] for i in range(1,k)))
    return [F(x,r) for x in p], t

def log_majorants(r):
    R=4*r-4
    coeff=[[round(B*F(z)) for z in line.split()] for line in
           (DATA/f'fit{r}.txt').read_text().splitlines()]
    D=len(coeff[0])-1
    assert S%(2*T)==0 and all(len(c)==D+1 for c in coeff)
    lo,hi=moments(r,D)
    powers=[S**(D-j) for j in range(D+1)]
    logs=[0]+[log_upper(R*i,S)*S**D for i in range(1,S+3)]
    previous=None
    out=[]
    for i in range(T):
        a=(2*i+1)*S//(2*T)
        c=coeff[round(F(a*(len(coeff)-1),S))]
        if c!=previous:
            v=[c[j]*powers[j] for j in range(D+1)]
            values=[]
            for u in range(S+1):
                y=0
                for z in reversed(v):
                    y=y*u+z
                values.append(y)
            previous=c
        pad=S//(2*T)+1
        shift=max(logs[abs(u-a)+pad]-values[u] for u in range(S+1))
        err=F(sum(j*(j-1)*max(c[j],0) for j in range(D+1)),8*S*S)
        mean=sum(c[j]*(hi[j] if c[j]>=0 else lo[j])*F(1,R**j) for j in range(D+1))
        out.append((F(shift,S**D)+err+mean)/B)
    return out

def cut(r,n):
    ts=moments(r,40)[1]
    R=4*r-4
    lo,hi=0,T
    while hi-lo>1:
        i=(lo+hi)//2
        if any((R*i)**j>=n*ts[j]*T**j for j in range(1,41)):
            hi=i
        else:
            lo=i
    return hi

def small(r,n,logs,stop):
    R=4*r-4
    return F(R,T*W)*sum(exp_bound(n*logs[i]-F(i*R,T),True) for i in range(stop))

def root_up(x,r):
    # Start above the root and apply integer Newton steps.
    h=1<<ceildiv(x.bit_length(),r)
    while True:
        y=((r-1)*h+x//h**(r-1))//r
        if y>=h:
            assert h**r<=x<(h+1)**r
            return h+1
        h=y

def large(r,ns,do_low,do_up):
    R=4*r-4
    e0=exp_bound(F(-R),False)
    e1=exp_bound(F(-R),True)
    s0=exp_bound(-F(1,STEP),False)
    s1=exp_bound(-F(1,STEP),True)
    coef=[v*STEP**i for i,v in enumerate(laguerre(r))]
    ll={n:0 for n in ns}
    uu={n:0 for n in ns}
    for a in range(R*STEP,END*STEP):
        b=a+1
        e0=e0*s0//W
        if do_low:
            w=((2*a-R*STEP)*B+2*isqrt(a*(a-R*STEP)*B**2))//(4*STEP)
            assert w>=(r-1)*B
            v=w**(r-1)//(w-B)**(r-2)
            for n in ns:
                ll[n]+=e0*v**n
        if do_up:
            z=0
            for h in coef:
                z=z*b+h
            assert z>0
            v=root_up(z*B**r//STEP**r,r)
            for n in ns:
                uu[n]+=e1*v**n
        e1=ceildiv(e1*s1,W)
    for n in ns:
        assert END>n
        ll[n]=F(ll[n],STEP*W*B**n)
        uu[n]=F(uu[n],STEP*W*B**n)+F(e1*END**(n+1),W*(END-n))
    return ll,uu

def norm(r,n):
    return factorial(n)*F(n-r,n)**n

def run(ranges):
    lows,ups={},{}
    for r in sorted(set(ranges)|{q-1 for q in ranges}):
        ns=sorted(set(ranges.get(r,[]))|set(ranges.get(r+1,[])))
        print('Checking forbidden degree',r,flush=True)
        logs=log_majorants(r)
        ll,uu=large(r,ns,r in ranges,r+1 in ranges)
        for n in ns:
            if n in ranges.get(r,[]):
                lows[r,n]=(ll[n]-small(r,n,logs,cut(r,n)))/norm(r,n)
            if n in ranges.get(r+1,[]):
                ups[r,n]=(uu[n]+small(r,n,logs,T))/norm(r,n)
    for r,ns in ranges.items():
        for n in ns:
            l,u=lows[r,n],ups[r-1,n]
            print('n=%d r=%d k=%d  lower >= %d/10^6, upper <= %d/10^6'
                  %(n,r,n-r,10**6*l//1,-(-10**6*u//1)),flush=True)
            assert l>u

if __name__=='__main__':
    assert __debug__, 'Run without -O'
    cases={4:range(12,16)}
    if 'extended' in sys.argv:
        cases.update({5:range(16,20),6:range(19,24),7:range(23,28),8:range(26,32)})
    run(cases)
