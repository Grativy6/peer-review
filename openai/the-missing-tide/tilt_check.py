"""Exact Laurent recurrence for both skies. Standard library, no orbit model."""
from fractions import Fraction as F
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run without -O")

def source(b, h, w, q, z, order):
    # V = w/sqrt(1-s L+s^2 D). Differentiate and compare powers in s.
    # q is the horizontal radius, z the vertical displacement.
    D = (b*b+h*h)*(q*q+z*z)
    rows = [{0:F(w)}]
    for n in range(1,order+1):
        a = rows[-1]
        prior = rows[-2] if n>1 else {}
        row = {}
        for m in range(-n,n+1):
            la = b*q*(a.get(m+1,0)+a.get(m-1,0))+2*h*z*a.get(m,0)
            row[m] = F(2*n-1,2*n)*la - F(n-1,n)*D*prior.get(m,0)
        rows.append(row)
    return rows

def compare(p,q,z,H):
    sky = []
    for parity in [0,1]:
        sky.append([source(i,H if i%2==parity else F(0),comb(p,i),q,z,p+1)
                    for i in range(1,p+1)])
    def delta(n,m):
        return sum(a[n][m]-b[n][m] for a,b in zip(*sky))
    for n in range(1,p+1):
        for m in range(1,n+1):
            assert delta(n,m)==delta(n,-m)==0
    expected = (2*(p+1)*F(comb(2*p+2,p+1),4**(p+1))*z*q**p
                *H*(-1)**p*factorial(p))
    assert delta(p+1,p)==expected
    assert bool(expected)==bool(q*z)
    if (q,z)==(1,0):
        assert delta(2,0)==H**2/2

count = 0
for p in range(1,13):
    for q,z in [(1,0),(0,1),(1,1),(F(3,5),F(-4,5)),(F(11,6),F(1,7))]:
        for H in [F(1),F(2,5)]:
            compare(p,q,z,H)
            count += 1
print('PASS',count,'paired skies and probes, p = 1..12, including both zero gains')
for d,expect in [((9,16),41),((16,9),34)]:
    assert sum(d)==25 and d[0]+2*d[1]==expect
    assert sum(F(3*b*b,4)-F(x,2) for b,x in enumerate(d,1))==F(-35,4)
print('PASS exchanged radii, identical planar mean and unequal first weighted moments')
