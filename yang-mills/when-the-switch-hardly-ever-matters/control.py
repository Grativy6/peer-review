"""Exact controls for the variance identity, not a Yang–Mills simulation."""
from fractions import Fraction as F
from itertools import product, permutations
from collections import defaultdict

def test(y, order, w, c=F(2)):
    # Reference measure is uniform. Fold along flips of later coordinates.
    n=len(order)
    N=len(y)
    old=new=F()
    for i,j in enumerate(order):
        bins=defaultdict(list)
        for x in range(N):
            key=tuple(x>>k & 1 for k in order[:i+1])
            bins[key].append(x)
        t=1<<j
        m=s=F()
        pieces=[]
        for group in bins.values():
            G=sum(w[x]*(y[x]-y[x^t]) for x in group)/N
            Q=sum((w[x]+c*w[x^t])/(1+c) for x in group)/N
            m+=abs(G)
            s+=G**2/Q
            pieces.append((G,Q))
        assert s-m*m==sum(Q*(abs(G)/Q-m)**2 for G,Q in pieces)
        old+=m*m
        new+=s
    assert old<=new
    return old,new

def variance(y):
    n=len(y)
    return F(sum(x*x for x in y),n)-F(sum(y),n)**2

assert __debug__
cases=0
for y in product((0,1),repeat=8):
    for order in permutations(range(3)):
        v,j=test(y,order,[F(1)]*8)
        assert j==4*variance(y)
        test(y,order,[F(2*(i+1),9) for i in range(8)])
        cases+=2
print('PASS',cases,'three-bit tables including both laws and all orders')
for n in range(1,11):
    y=[0]*(2**n-1)+[1]
    v,j=test(y,range(n),[F(1)]*len(y))
    assert j==4*variance(y) and v/j==F(n,2**n-1)
    if n in (3,10):print('corner n',n,'old share',v/(4*variance(y)),'new share',j/(4*variance(y)))
# Room B's analytic inequalities at a particular finite depth.
d=60
survival2=1-2*F(3,4)**d
ratio=4*F(6,7)**d/survival2
assert survival2>F(999999,1000000)**2 and ratio<F(1,2500)
print('depth',d,'lower bound on squared retention',float(survival2),'upper bound on old scaled response',float(ratio))
