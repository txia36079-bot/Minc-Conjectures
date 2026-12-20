import sympy as s
from itertools import permutations
a,b,c,u,v,w=s.symbols('a b c u v w')
H={ 'VW':a,'UW':b,'UV':c,'UU':u,'VV':v,'WW':w}
def value(rows):
    total=0
    for i,j,k,l in permutations(range(4)):
        x,y=rows[k][2],rows[l][2]
        if k>l or not x or not y: continue
        total+=rows[i][0]*rows[j][1]*H[''.join(sorted([x[0],y[0]]))]*(1 if x[0]==y[0] else s.Rational(len(x)*len(y),4))
    return s.expand(total)
init=value([(2,1,''),(1,0,'UU'),(0,1,'VV'),(0,1,'WW')])
assert s.expand(init-a-2*b-2*c)==0
for X,Y,Z,delta in [('U','V','W',a-b-c+u),('V','U','W',v-c),('W','U','V',w-b)]:
    out=value([(1,0,Y*2),(0,1,Z*2),(1,1,X),(1,1,X)])
    print(X,init,out,s.expand(out-init))
    assert s.expand(out-init-delta)==0
G=s.Matrix(((2*(b+c-a),c,b),(c,2*c,a),(b,a,2*b)))
assert s.expand(G.det()-2*(a-b-c)*(a*a-3*b*c))==0
z,q=s.symbols('z q')
def value3(L):
    return s.expand(sum(L[i][0]*L[j][1]*L[k][2] for i,j,k in permutations(range(3))))
assert value3([(2,1,0),(1,1,z),(0,1,q)])==2*z+3*q
assert value3([(2,1,0),(1,0,q),(0,2,z)])==z+4*q
assert value3([(1,1,q),(1,1,z),(1,1,0)])==2*(q+z)
print('identities ok')
