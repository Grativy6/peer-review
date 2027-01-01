"""Exact rational checks of the algebra. No orbit integration or gate simulation."""
from fractions import Fraction as F
from math import comb
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")

def c(n):
    return F(comb(2*n,n),4**n)

def circle(b,d,N):
    # Real rays. Expand the original square-root kernel using its ODE.
    # Coefficients at negative harmonics are stored too.
    p = [{0:F(1)}]
    for n in range(1,N+1):
        a = p[-1]
        prev = p[-2] if n>1 else {}
        p.append({m: (F(2*n-1,2*n)*b*(a.get(m-1,0)+a.get(m+1,0))
                      - F(n-1,n)*d*prev.get(m,0))
                  for m in range(-n,n+1,2)})
    return p

def static():
    cases = 0
    for u,h,w in product(range(1,6),range(-5,6),[F(1),F(4,7)]):
        b = F(u,3)
        d = b*b+F(h,5)**2
        p = circle(b,d,16)
        for m in range(15):
            assert p[m][m] == c(m)*b**m
            A = (m+2)*c(m+2)*b*b
            B = (m+1)*c(m+1)
            assert (w*b**m*A-w*p[m+2][m])/B == w*b**m*d
            cases += 1
    print('PASS',cases,'pairs of coefficients via independent recurrence')
    for size in range(2,11):
        nodes = list(range(1,size+1))
        d = [F(i*i + 2**size) for i in nodes]
        other = [z + (-1)**j*comb(size-1,j) for j,z in enumerate(d)]
        assert all(z>i*i for z,i in zip(other,nodes))
        def band(dist):
            rows = [circle(b,D,size+1) for b,D in zip(nodes,dist)]
            return [sum(row[m+2][m] for row in rows) for m in range(size)]
        x,y = band(d),band(other)
        assert x[:-1]==y[:-1] and x[-1]!=y[-1]
    print('PASS identical shorter prefixes, distinct last coefficient for p=2..10')

def rotate_test():
    # Polynomial jets in yaw to order four, rational cos/sin at the base.
    def mul(a,b):
        return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(5)]
    def plus(a,b):
        return [x+y for x,y in zip(a,b)]
    def times(c,a):
        return [c*x for x in a]
    def one(t,point):
        x,y,z = point
        X = [x,-y,-x/2,y/6,x/24]
        length = x*x+y*y+z*z
        out = [F(0)]*5
        for b,h in [(1,2*t),(2,-t)]:
            l = times(b,X)
            l[0] += h*z
            # Cubic from 3 c3=5 l c2-2 d c1.
            d = length*(b*b+h*h)
            q = times(F(3,2),mul(l,l))
            q[0] -= d/2
            out = plus(out,times(F(1,3),plus(times(5,mul(l,q)),times(-2*d,l))))
        return out
    def raw(t,points):
        jet = [F(0)]*5
        for mass,p in points:
            jet = plus(jet,times(mass,one(t,p)))
        return [jet[i]*n for i,n in enumerate([1,1,2,6,24])][1:]
    def read(v):
        return [(v[2]+4*v[0])/3,(v[3]+4*v[1])/3]
    def sq(v):
        return sum(x*x for x in v)
    count = bad = 0
    for k in range(-4,5):
        for z in [F(0),F(1,9),F(1,2)]:
            p = (F(16-k*k,16+k*k),F(8*k,16+k*k),z)
            # Noncoincident centered toy triples on the turnaround ray.
            pts = [(F(1,4),times(F(3),p)),(F(1,4),times(F(-2),p)),
                   (F(1,2),times(F(-1,2),p))]
            zer = raw(F(0),pts)
            def diff(t):
                return plus(raw(t,pts),times(-1,zer))
            u = read(diff(F(1)))
            assert (sq(u)==0)==(z==F(1,2))
            for j in range(-8,9):
                t = F(j,8)
                d = diff(t)
                assert read(d)==times(t*t,u)
                bad += d[:2]!=times(t*t,diff(F(1))[:2])
                count += 1
    assert bad>0
    print('PASS',count,'yaw jets including blind cones, unfiltered scaling fails on',bad)

def fixed_mass():
    def twin(h,k):
        rows = [(F(1),F(1),h),(F(2),F(2),k)]
        return rows+[(3*b,w/9,-3*z) for b,w,z in rows]
    A,B = twin(F(0),F(8,3)),twin(F(4,3),F(0))
    def masses(S):
        return sorted(w*w/(b*b+z*z) for b,w,z in S)
    assert masses(A)==masses(B)
    def stats(S):
        assert sum(w*b*z for b,w,z in S)==0
        return sum(w*(b*b-2*z*z)/4 for b,w,z in S),sum(w*b*(b*b-4*z*z) for b,w,z in S)
    a,u = stats(A)
    b,v = stats(B)
    assert (a-b,u-v)==(F(-112,9),F(-1280,3))
    print('PASS matched mass multiset, differences',a-b,u-v)

static()
rotate_test()
fixed_mass()
