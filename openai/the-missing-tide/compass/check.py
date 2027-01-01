"""Recompute from all five positions, velocities and Newton pairs.
Exact rationals with integer-sqrt enclosures only for the final inverse cubes.
"""
from fractions import Fraction as R
from itertools import combinations, product
from math import isqrt
from collections import Counter, defaultdict

if not __debug__:
    raise RuntimeError("Run without -O")
def vec(*x):return tuple(map(R,x))
def op(a,b,f):return tuple(f(x,y) for x,y in zip(a,b))
def add(a,b):return op(a,b,lambda x,y:x+y)
def sub(a,b):return op(a,b,lambda x,y:x-y)
def scale(k,a):return tuple(k*x for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))
def total(vs):return tuple(map(sum,zip(*vs)))
def norm(a):return dot(a,a)
def center(vs):
    c=scale(R(1,len(vs)),total(vs))
    return [sub(v,c) for v in vs]
def spin(q,v):return total(cross(x,y) for x,y in zip(q,v))
def kernel_bound(r2):
    # k^2 <= S^2/r2^3 < (k+1)^2 for inverse cube.
    S=10**40
    r=S*S/r2**3
    k=isqrt(r.numerator//r.denominator)
    assert k*k<=r<(k+1)**2
    return R(k,S),R(k+1,S)
def sky(a,L,u,v,s):
    pos=[vec(a,0,a),vec(a,0,-a),vec(-2*a,0,0),vec(L,0,L*s),vec(0,L,0)]
    vel=[vec(3*u,v,u),vec(-3*u,v,u),vec(0,-2*v,-2*u),vec(1,0,0),vec(4,0,1)]
    assert spin(pos[:3],vel[:3])==vec(0,0,6*a*v)
    q,w=center(pos),center(vel)
    assert total(q)==total(w)==vec(0,0,0)
    K=sum(map(norm,w))/2
    assert K==12*u**2+3*v**2+R(32,5)
    J=spin(q,w)
    assert J==vec(4*L/5,L/5,6*a*v-3*L)
    pairs=Counter(norm(sub(q[i],q[j])) for i,j in combinations(range(5),2))
    assert min(pairs)>0 and sum(pairs.values())==10
    # Affine straight-path data for each source at all times.
    # Same horizontal coordinates and squared-radius polynomial suffice.
    data=[(x[:2],t[:2],norm(x),2*dot(x,t),norm(t)) for x,t in zip(pos[3:],vel[3:])]
    # Derivatives of |AC|^2 - |BC|^2, without using the reduced formula.
    diff=slope=kin=R(0)
    terms=defaultdict(R)
    for i,sign in ((0,1),(1,-1)):
        x=sub(q[i],q[2])
        y=sub(w[i],w[2])
        diff+=sign*norm(x)
        slope+=sign*2*dot(x,y)
        kin+=sign*2*norm(y)
        for j,weight in ((i,1),(2,-1)):
            for k in range(5):
                if k==j:continue
                displacement=sub(q[k],q[j])
                terms[norm(displacement)]+=sign*weight*2*dot(x,displacement)
    assert diff==kin==0 and slope==48*a*u>0
    lo=hi=kin
    for r2,m in terms.items():
        vals=[m*b for b in kernel_bound(r2)]
        lo+=min(vals); hi+=max(vals)
    assert (lo>0 if s==1 else hi<0)
    # Actual exterior squared-distance rate.
    speed=2*dot(sub(q[3],q[4]),sub(w[3],w[4]))
    assert speed==(-6-2*s)*L
    return (K,J,pairs,data,slope), (lo,hi)

n=0
for a,L,u,v in product([R(1,10),R(1,16),R(1,20)],map(R,[1,2,4,16,64,1024]),[R(1),R(2)],[R(1),R(3)]):
    common,(lo,hi)=sky(a,L,u,v,1)
    other,(bl,bh)=sky(a,L,u,v,-1)
    assert common==other and (lo,hi)==(-bh,-bl)
    if n==0:
        print('Example at a=1/10, L=1, u=v=1')
        print('slope',common[-1], 'positive curvature enclosed in',lo,hi)
        print('approximate magnitude',float(lo))
    n+=1
print('PASS',n,'mirror pairs, 10 potential terms per world, affine records, barycentric levels and opposite curvature')
