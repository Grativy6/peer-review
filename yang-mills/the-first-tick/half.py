"""Outward integer enclosure of the limiting half-correlation time.
N midpoint samples per axis. No floating point in the bound or comparisons.
See PROOF.md for the smooth quadrature error. Python 3.11+."""
from math import isqrt
from fractions import Fraction as F
from functools import lru_cache
import sys
D=1<<31
def up(a,b):return -(-a//b)
def ceilroot(a):return isqrt(a-1)+1
@lru_cache(None)
def twicecos(k,n):
    # Enclose 2 cos(pi k/n) for 0<=k<=n, n a power of two, scaled by D.
    if k==0:return 2*D,2*D
    if 2*k==n:return 0,0
    if 2*k>n:
        a,b=twicecos(n-k,n)
        return -b,-a
    a,b=twicecos(k,n//2)
    return isqrt((2*D+a)*D),ceilroot((2*D+b)*D)
def edge(n,i):
    a,b=twicecos(2*i+1,2*n)
    return 2*D-b,2*D-a
def mode(l,h):
    # r=2/(2+d+sqrt(d(d+4)))
    lo=2*D*D//(2*D+h+ceilroot(h*(h+4*D)))
    hi=up(2*D*D,2*D+l+isqrt(l*(l+4*D)))
    return lo,hi
def box(n):
    assert n>=2 and not n&(n-1)
    w=[edge(n,k) for k in range(n)]
    # compare s=697/4096 from below and s=1395/8192 from above
    a=b=0
    for i,(xl,xh) in enumerate(w):
        for j in range(i+1):
            yl,yh=w[j]
            for k in range(j+1):
                zl,zh=w[k]
                l,h=mode(xl+yl+zl,xh+yh+zh)
                low=D*(D-h)//(D+h); high=up(D*(D-l),D+l)
                for p in range(1,14):
                    l=isqrt(D*l);h=ceilroot(D*h)
                    if p<=12 and (697>>(12-p))&1:low=low*l//D
                    if (1395>>(13-p))&1: high=up(high*h,D)
                m=1 if i==k else 3 if i==j or j==k else 6
                a+=m*low;b+=m*high
    err=F(22,7*n*n)
    return F(4*a,3*D*n**3)-err,F(4*b,3*D*n**3)+err
if __name__=='__main__':
    n=256
    a,b=box(n)
    print(n,'cubed; scale',D)
    print('Lower amplitude at 697/4096:',a)
    print('Upper amplitude at 1395/8192:',b)
    assert a>0 and 2*a*a>1 and b>0 and 2*b*b<1
    print('PASS 0.170166015625 < limiting half time in ticks < 0.1702880859375')
