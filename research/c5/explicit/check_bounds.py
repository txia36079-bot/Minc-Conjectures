"""Audit of the displayed scalar majorants for the C5 research note.
Run with python3, from any directory. The estimates use rational comparisons.
Scope: no symbolic proof of the underlying matrix inequalities is attempted.
"""
from fractions import Fraction as F
from math import comb, factorial, isqrt, prod
if not __debug__:
    raise RuntimeError("Run without -O to retain all assertions")
q=F
def show(name,x,bound):
    print(f"{name:29} {float(x):.10g}  <  {float(bound):.10g}")
    assert x < bound, name

def root_hi(x):
    x=F(x)
    a=10**20
    return F(1+isqrt((x.numerator*a*a)//x.denominator),a)
def exp_hi(x):
    assert 0<=x<=10
    return sum(x**j/factorial(j) for j in range(60))+x**60/factorial(60)/(1-x/61)
def exp_lo(x):
    return sum(x**j/factorial(j) for j in range(60))
ln10=F('2.30259')
assert exp_lo(ln10)>10 and exp_hi(F('2.30258'))<10
k=10**23
logk=23*ln10
b=root_hi(F(1,k))
s=290*b
f=F('1.00001')
assert 210*((1+s)**5-1)<F('.002')
assert 1+2*s<f and F('1.0001')*root_hi(143**2+3)<145
assert 1+q(6,10**7)<f
assert f*(f*f/2+F('4.2')*f)<5
assert (5*f*f+3*f/2)*f*f<8
assert F('3.1')*f+F('4.2')*f*f/2+F('13.2')*f*f+8*s<20
assert f**4*(8*F('3.1')*s+10+F('6.3')+46)<F('62.4')
assert F('62.4')*f+8*F('1.01')+10*f*f+40*s<85
assert 85+(f+f**3)*171<428
assert F('3.1')*(f+f**3)<F('6.3')
assert 428*f*f+f**3/2+15*f**3<460
assert 84**2>30**2+1077+58*84
assert 74**2>F('1.5')**2+1077+58*74
assert F('3.01')**2+4*f**6/2<F('3.4')**2
assert F('2.01')**2+4*f**6/2<F('2.46')**2
assert 2*(21*F('3.01')+12*2*s+F('1.06'))<132
assert 2*(21*F('2.01')+12*2*s+F('1.06'))<89
assert 84*F('3.4')+132+1+F('2.01')+60<600
assert 84*F('2.46')+89+1+F('2.01')+60<380
assert 5*145**2+355*142+141*420+1 < 11*145**2
assert 24*145**2+1+62*184<29*145**2
assert s<F(1,10**8)
assert F('.35')/(9*(1-1/exp_lo(q(5)))*(1-exp_hi(q(1))*F(1,10**4)))<F('.05')
assert exp_hi(q(1))/8<F('.35')
print('Local estimates, weighted cuts')
def cut(L,g,c): return 3*(F('2.2')*L+11)*g*90**2*c**7
for i,(g,c,limit) in enumerate([(1200,145,'50.2'),(760,62,'.083'),(760,F('1.5'),'.128')]):
    assert (4*F('2.2')*logk+22)*g*c*b<1
    show('cut '+str(i+1), cut(logk,g,c)*(b if i==2 else F(1,k)),F(limit))
show('older cut at 10^24',cut(24*ln10,760,160)/10**24,F('6.58'))
assert cut(22*F('2.30258'),1200,145)/10**22>480
assert 120*(90000*22*F('2.30258'))**3>10**22
assert (74*F('1.42')**2+120*b*F('1.42'))<150
assert 150**2+2*34 <160**2 and F(80,1)/F('.999')**2<81
assert 10**6*F('1.42')**3*b+341*b*b<F('.001')
assert 81**2/8000 < F('.999')
assert f**4*(8*F('3.1')*81*s+810+F('4.2')*(81+82*s)+46*81)<4900
print('Column system, truncations')
r0=1+q(1,40000)
theta=1-q(1,8000)
Q=400000
upper_sum=2*(exp_hi(q(2*36001,40000))-1)/(r0*r0-1)
upper_sum+=160*exp_hi(q(2*36001,40000))/exp_lo(q(36000,8000))/(1-r0*r0*theta)
show('resolvent l1', upper_sum,Q)
assert 160**2 * b*b*r0**2/(1-r0**2*theta) < F('.01')
assert 2+160*F('1.1')**2/(1-F('1.1')**2/4)<Q

assert (1+150*b)**202-1 < F('.0000001')
assert 150*b*202**2/(1-150*b*202**2)<F('.0001')
assert 2*F('2.1')**2/F('.99')**2+10/F('.99')<20
assert Q*400*b<1 and F('2.01')+Q*10**4*b<3
u=F('0.00001')
a=10**9*b
m1=int(90000*logk)+1
m2=int(80*logk)+1
for m,c,h,R in [(m1,1200,F('4.53'),r0),(m2,1650,F('6.2'),F('1.1'))]:
    r=m+1
    assert (1+2*R)**2*R**2/2<h
    assert h*(1+u)*256+25<c
    # (r+1)/sqrt(r) increases. This is an endpoint bound for the entire range.
    row1=F('2.01')/256+Q*(c*b*(root_hi(r)+1)/16+u/240)
    row2=((F('3.53')*16+F(1,16))*b*root_hi(r)+c*(r+1)*b*b+u*root_hi(r)*b/15)/u
    show('F row',row1,F('.24'))
    show('Z row',row2,F('.24'))
    assert Q*h*(1+u)*16*16<10**9
    assert h*256*(1+u)*201*b/u<10**9
assert F('.24')+F('.5')<1
assert 16*k*k*b*2*10**8*(2*a)**100*k**5<F('.01')
# log(1+x) >= x-x^2/2. The two exponents permit k^-2.2 and k^-7.5.
assert 90000*(q(1,40000)-q(1,2*40000**2))>F('2.2')
assert 80*(F('.1')-F('.005'))>F('7.5')
assert 16**10*10**130 < k**7
assert q(16,k)<F('.01')
for m in (m1,m2):
    ratio=q(2*m,k)+q(4,k)
    assert m*ratio < F('.001')
    assert m*ratio/(1-m*ratio)<7*q(m*m,k)
assert q(15*m1**3,k)<F('.017') and q(15*m2**3,k)<F('.002')
show('first excess-one factor',q(120*m1**3,k),F('.131'))
show('fine excess-one factor',q(120*m2**3,k),F('.001'))
print('Graph weights and comparison')
def skeleton(d):
    return sum(q(2**j*prod(range(1,2*(j+d),2))*comb(2*d-1,j-1),
                 factorial(j)*3**j) for j in range(1,2*d+1))
counts=[0,6,310,33000,5200000,1100000000]
for d in range(1,6): assert skeleton(d)<counts[d]
assert 8*3*(1+q(2,3))**2<70
assert 2*71000+160*16000/exp_lo(q(70999,16000))<200000
assert 16+q(320,128)<20
assert q(25600*16000,k)<1
# Relative to (33), 1/1800 is an upper bound on k^(-1/7).
assert 1800**7<k
assert 4+q(160,1799)<F('4.1')
assert 2+q(1,1799)<F('2.1')
for d,T,R,bound in [(2,200000,4,16*10**19),(2,20,4,16*10**7),(5,F('4.1'),F('2.1'),4*10**16)]:
    assert q(210*(m1+1),k)*T*T*R<F('.002')
    upper=counts[d]*T**(2*d-1)*R**(d+1)
    upper+=q((70*(d+1))**(d+1),k)*T**(2*d+1)*R**(d+2)/F('.998')
    show('sum d >= '+str(d),upper,bound)
assert (q(160**2*8000,k)+q(m1*6*200000*16,k)+q(m1*16*10**19,k*k))<1
assert (1-F('.017'))/4-(1+F('.017'))*F('.131')>F('.11')
assert (F('1.017')*q(32*10**19,k)+q(2,10**12))/F('.11')<F('.03')
assert F(1,k)+root_hi(F('.03'))<F('.25')
assert F('.998')/4-F('1.002')*F('.001')>F('.24')
assert (F('1.002')*32*10**7+q(2,k**4))/F('.24') < 2*10**9
assert (1+root_hi(2*10**9))**14<k**3
# Bounds uniform for k>=10^23 after taking out the indicated powers.
assert 2*4*10**16*F(1,k) <= F('0.0000008')
fixed=F(0)
tails=F(0)
for d,L,budget in [(2,34,'.0024'),(3,36,'.0001'),(4,37,'.0031')]:
    assert q(L+1,L+2-3*d)/1800 < F('.001')
    # Tail is coefficient times k^(-z/14). No fractional powers needed.
    A=8*counts[d]*comb(L,3*d-1)*160**(2*d-1)
    z=14*d-63+2*(L+1-6*d)
    assert z>0 and A**14 < F(budget)**14*k**z
    tails+=F(budget)
    print('long, d =',d, ' '*18,'<',budget)
    U=counts[d]*comb(L,3*d)
    if d==2: fixed+=U*q(2**L*L,k)
    if d==3: fixed+=U*(q(2**L*L,k*k)+30*b**3)
    if d==4: fixed+=U*2**L*L*(q(L,k**3)+33*b**3)
show('short, nonterminal',fixed,F('.0026'))
exception=(30*counts[3]+3*counts[4])*b
show('short, terminal',exception,F('.000053'))
N=F('.001')+tails+fixed+exception+F('.0000008')
show('noncycles / delta',N,F('.010'))
assert F('.998')/4-F('1.002')*F('.010')-2*b**3>F('.22')
print('All listed scalar inequalities passed.')
