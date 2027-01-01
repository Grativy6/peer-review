"""Rational enclosures of first three shape derivatives directly from all pairs.
No use of the reduced triangle response or orbit integration."""
from fractions import Fraction as F
from math import isqrt
if not __debug__:raise RuntimeError('Run without -O')

class Interval:
    def __init__(self,l,r=None):
        self.l,self.r=F(l),F(l if r is None else r)
        assert self.l<=self.r
    def __neg__(self):return Interval(-self.r,-self.l)
    def __add__(self,w):
        w=box(w)
        return Interval(self.l+w.l,self.r+w.r)
    __radd__=__add__
    def __sub__(self,w):return self+-box(w)
    def __rsub__(self,w):return box(w)+-self
    def __mul__(self,w):
        w=box(w)
        q=[x*y for x in (self.l,self.r) for y in (w.l,w.r)]
        return Interval(min(q),max(q))
    __rmul__=__mul__
    def __truediv__(self,w):return self*(1/F(w))
    def inside(self,l,h):return F(l)<self.l<=self.r<F(h)
    def approx(self):return round(float((self.l+self.r)/2),10)
def box(x):return x if isinstance(x,Interval) else Interval(x)
def invcube(r2):
    scale=10**45
    value=scale**2/r2**3
    k=isqrt(value.numerator//value.denominator)
    assert k*k <= value < (k+1)**2
    return Interval(F(k,scale),F(k+1,scale))
def point(*x):return tuple(map(F,x))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def measure(s,u,k=1):
    # k=2 scales lengths by 4, time by 8 and velocities by 1/2.
    a=F(1,10)
    pos=[point(a,0,a),point(a,0,-a),point(-2*a,0,0),point(1,0,s),point(0,1,0)]
    vel=[point(3*u,1,u),point(-3*u,1,u),point(0,-2,-2*u),point(1,0,0),point(4,0,1)]
    pos=[[r*k*k for r in p] for p in pos]
    vel=[[r/k for r in p] for p in vel]
    acc=[[F(0)]*3 for i in pos]
    jerk=[[F(0)]*3 for i in pos]
    for i in range(5):
        for j in range(i):
            r=sub(pos[j],pos[i]);h=sub(vel[j],vel[i])
            r2=dot(r,r);g=invcube(r2)
            for t in range(3):
                force=g*r[t]
                rate=g*(h[t]-3*r[t]*dot(r,h)/r2)
                acc[i][t]+=force;acc[j][t]-=force
                jerk[i][t]+=rate;jerk[j][t]-=rate
    def edge(i,j):
        r,v,w,h=[sub(row[i],row[j]) for row in (pos,vel,acc,jerk)]
        return [dot(r,r),2*dot(r,v),2*(dot(v,v)+dot(r,w)),6*dot(v,w)+2*dot(r,h)]
    ac,bc,ab=edge(0,2),edge(1,2),edge(0,1)
    S=[x+y for x,y in zip(ac,bc)]
    diff=sub(ac,bc)
    assert diff[0]==S[1]==ab[1]==0 and diff[1]>0
    p=diff[1]/S[0]
    q=diff[2]/S[0]
    z2,z3=[(ab[i]-ab[0]/S[0]*S[i])/S[0] for i in (2,3)]
    curve=(p*z3-3*q*z2)/p**4
    assert (s*q).l>0 and (q+p*p).l>0
    return diff[2],q,q+p*p,z2/p**2,curve

for u in (F(1,4),F(1)):
    for sign in [1,-1]:
        D=measure(sign,u)
        E=measure(sign,u,2)
        for x,y,c in zip(D,E,[4,64,64,1,1]):
            assert (x-c*y).inside('-1e-32','1e-32')
        if u==F(1,4):
            if sign==1:assert D[-1].inside('0.1330','0.1331')
            else:assert D[-1].inside('-0.1735','-0.1734')
        else:
            assert D[-1].r<0  # negative control, no universal sign claim
        print('u',u,'sigma',sign,'F2 D2 ratio2 Zdd Zddd',*[x.approx() for x in D])
print('PASS 8 evaluations, 10 Newton pairs each, incl 4x length / 8x time and negative control')
