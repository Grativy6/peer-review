"""Independent vector torque check of the planar variant, floating point only."""
from math import sqrt,dist,isclose
def cross(x,y):return [x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3)]
def diff(x,y):return [a-b for a,b in zip(x,y)]
def times(x,c):return [a*c for a in x]
def total(vs):return [sum(x) for x in zip(*vs)]
if not __debug__:raise RuntimeError('Run without -O')
r=.25
q=[(r,0.,0.),(-r/2,sqrt(3)*r/2,0.),(-r/2,-sqrt(3)*r/2,0.)]
for L in (1.,2.,8.,64.):
    for s in (1.,-1.):
        bodies=q+[(L,0.,s*L),(0.,L,0.)]
        a=[total(times(diff(y,x),dist(y,x)**-3) for y in bodies if y!=x) for x in q]
        torque=total(cross(x,f) for x,f in zip(q,a))
        prediction=-s*L*r*((2*L*L-2*L*r+r*r)**-1.5-(2*L*L+L*r+r*r)**-1.5)
        assert isclose(torque[1],prediction,rel_tol=1e-10,abs_tol=1e-15)
        assert s*torque[1]<0
        W=[total(times(x,dist(x,y)**-3) for x in q) for y in bodies[3:]]
        assert abs(cross(*W)[2])>0
print('PASS 8 direct torque checks, two independent columns throughout this grid')
