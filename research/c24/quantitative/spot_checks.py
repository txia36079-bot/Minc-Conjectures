from decimal import Decimal as d, getcontext,ROUND_CEILING
getcontext().prec=65
def ceil(r): return r.to_integral_value(rounding=ROUND_CEILING)
pi=d('3.1415926535897932384626433832795028841971693993751058209749445923078')
b=d(10)**-8
def update(P,N,x,k):
    D=P+N
    def Y1(r):
        z=d('1.08')*k*(-(1-r-4*b*b).ln()+d('4.5')*x)
        lo,hi=0,50000
        while hi-lo>1:
            mid=(lo+hi)//2
            y=d(mid)/100000
            psi=d('.984')*y+d('1.025')*k*(y+(1-y).ln())
            if psi>z: hi=mid
            else: lo=mid
        return d(hi)/100000
    def Y2(a):
        return (ceil(100000*d('1.08')*k/(d('.993')-d('1.025')*k)*(a+d('4.5')*x))+1)/100000
    def B(y):
        assert y<d('.5')
        e=1-(y/(1-y))**2
        return (1-e.sqrt())/e
    y1=Y1(D)
    l=((1+P)/(1-N)).ln()
    y2=Y2(l)
    assert l+d('4.5')*x<1
    B0,B1=(B(Y1(0)),B(y1)) if y1<=y2 else (B(Y2(0)),B(y2))
    def bound(C2,sign):
        C2*=d('6.001')
        a=d('1.023')*k*(C2/(1+C2)).sqrt()+d('0.00001')
        return ceil(1000000*(d('1.02')*x+a)/(1-sign*a))/1000000
    return bound((1+P)*B0+P*B1/D,1),bound(B0+N*B1/(D*(1-D)),-1)
for (p,n,x,k),num in [(('.565','.270','.01','.346'),25),(('.05','.05','.00195','.42'),15)]:
    p,n,x,k=map(d,(p,n,x,k))
    for i in range(1,num+1):
        p,n=update(p,n,x,k)
        if i in (5,10,15,25): print('p12',x,i,p,n)
def bound20(y):
    U=71*d('1.62')/(140*y)**2
    s=d('1.8')*b
    T0=d('.70')*U
    T1=d('1.30')*U+d('1.4')*s
    T2=d('3.2')*U+d('2.6')*s
    S=d('1.02')
    r=d('.501')
    ss=d('1.8')/(140*y)
    bb=1/(140*y)
    err=(S*T1+r*T0+d('.06')*ss)/(1-T0)
    prod=(S*S*T2+(r*r+2*bb*bb)*T0+4*ss*(d('.50')*S+d('.70')*ss))/(1-T0)+2*r*err+err**2
    q=(d('.73')+d('.20')/(y+d('.01'))**2)/4-prod
    V0=d('1.005')/q
    l=d('.50101')+err
    ratio=d('6.5')*V0*d('1.001')**2/(70*pi)*(V0*l**2).exp()
    return ratio,q,y,V0,l
r=[bound20(d(i)/100) for i in range(85,200)]
print('p20 max ratio, q, y, V0, l',*max(r))
print('p20 min q', min(t[1] for t in r))
for xg,ell in [(('.01','.337'),1600000000),(('.00195','.409'),1600000000),(('.00085','.465'),1600000000),(('.2','.630'),3000),(('1','.750'),125)]:
    x,g=map(d,xg)
    print('p8',g,d('6.5')*d('1.03')**2*d('1.005')/(pi*ell*(g*x)**2)*(d('1.005')/g**2).exp())
xi=d('7e-7')
R,L,f,a0=map(d,('2.05','1.06','1.00001','.287'))
for v in (R*d('.021'),R**2):
    D0=11*d('3.1')*L*xi*v+f*(10*R*L*v+3*a0*d('4.2')*R**2*f+46*L**2*v)
    err=f*D0+11*d('1.01')*v+2*a0*f*28+(11*f*L+2*a0*f*f*R)*d('3.1')*xi*v
    print('p28',err)
for W,r,rr in [(50,4.4,6),(128,5.5,7),(1000,8,8),(10000,8,8)]:
    V,r,rr=d(W),d(str(r)),d(rr)
    def T(A,t):return (2/pi).sqrt()*(-A*t*t/2).exp()/(A*t)
    A=4/pi**2
    a=1-r**2/(12*V)
    t=r*r/(4*V)
    lower=1/(1+t/(2*(1-t))).sqrt()-(a**d('-1.5')+d('1.08')*a**d('-2.5')+d('.486')*a**d('-3.5'))/(2*V)-T(1,r)-T(A,r)
    upper=(1-rr**2/(12*V))**d('-1.5')+(rr**2+1/A)*T(A,rr)
    print('p5',W,lower,upper,upper/lower)
