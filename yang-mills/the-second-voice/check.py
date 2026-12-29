"""Rational checks for the examples and the finite decision rule."""
from fractions import Fraction as Q
from itertools import permutations,product
from random import Random

def require(x):
    if not x:raise ArithmeticError("failed control")
def plus(z,w):
    return z[0]+w[0],z[1]+w[1]
def mul(z,w):
    a,b=z;c,d=w
    return a*c-b*d,a*d+b*c
def conj(z):return z[0],-z[1]
def scale(a,v):return [mul(a,x)for x in v]
def mix(x,y,a):return [plus(p,q)for p,q in zip(x,scale(a,y))]
def inner(x,y):
    out=(0,0)
    for p,q in zip(x,y):out=plus(out,mul(conj(p),q))
    return out
def mag(z):return z[0]**2+z[1]**2
def sq(v):return inner(v,v)[0]
def area(x,y):return sq(x)*sq(y)-mag(inner(x,y))
def gauge(x,y):
    a,b=sq(x),sq(y)
    return 4*a*b-(sq(mix(x,y,(1,0)))-a-b)**2-(sq(mix(x,y,(0,1)))-a-b)**2
def apply(T,x):
    return [mul((t,0),z)for t,z in zip(T,x)]
def example():
    unit=(1,0);zero=(0,0);i=(0,1)
    x=[unit,unit,zero,zero];y=[i,(0,-1),zero,zero];z=[zero,zero,unit,unit]
    T=[Q(7,8),Q(1,8)]*2
    for n in range(33):
        for a,b in product(range(-4,5),repeat=2):
            def rd(w):
                v=mix(scale((a,0),x),w,(b,0))
                return inner(v,apply([t**n for t in T],v))[0]
            require(rd(y)==rd(z))
    for v,ratio,relative in [(y,Q(1,64),Q(7,64)),(z,Q(25,64),Q(25,64))]:
        w=mix(x,v,i)
        require(sq(apply(T,w))==ratio*sq(w))
        require(area(apply(T,x),apply(T,v))==relative**2*area(x,v))
    print("PASS 2673 real mixtures and both complex controls")
def measurements():
    rng=Random(447)
    for r in range(600):
        def vec():return [(rng.randrange(-4,5),rng.randrange(-4,5))for _ in range(4)]
        T=[Q(rng.randrange(1,10),10)for _ in range(4)]
        x,y=vec(),vec()
        if r%7==0:y=scale((r%3,2),x)
        if r%17==0:x=[(0,0)]*4
        a=apply(T,x);b=apply(T,y)
        require(gauge(x,y)==4*area(x,y)and gauge(a,b)==4*area(a,b))
        w=mix(scale((sq(a),0),y),x,mul((-1,0),inner(a,b)))
        require(sq(apply(T,w))==sq(a)*area(a,b))
        t=Q(1+r%9,10)
        def loss(v):return t*sq(v)-sq(apply(T,v))
        p=loss(x);q=loss(y)
        h=plus(mul((t,0),inner(x,y)),mul((-1,0),inner(a,b)))
        v=mix(scale((p,0),y),x,mul((-1,0),h))
        require(loss(v)==p*(p*q-mag(h)))
        if area(x,y)>0 and area(a,b)<=t*t*area(x,y) and sq(a)>t*sq(x):
            require(sq(w)>0 and sq(apply(T,w))<=t*sq(w))
    print("PASS 600 exact complex pencils, area checks and degeneracies")
def clocks():
    for a,b,c in permutations([Q(i,4) for i in range(1,11)],3):
        d=2*(a-b)*(b-c)*(c-a)
        scale=[(b*b-c*c)/d,(c*c-a*a)/d,(a*a-b*b)/d]
        def read(f):return sum(k*f(x) for k,x in zip(scale,[a,b,c]))
        require(read(lambda x:1+x*x)==read(lambda x:1-x*x)==0)
        require(read(lambda x:2*x)==1)
    print("PASS 720 closed translation triangles")
def order():
    # Two-component blocks. Slow transfer factors increase to one, fast retention is fixed.
    fast=Q(1,4)
    for j in range(1,41):
        slow=1-Q(1,j+2)
        require(slow*fast<Q(1,4))
        require((slow**2+fast**2)/2<Q(17,32))
        require(slow**2>Q(1,4))
    print("PASS 40 adjacent-pair controls")
if __name__=="__main__":
    example()
    measurements()
    clocks()
    order()
