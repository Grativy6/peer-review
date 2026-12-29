"""Rational controls for The Last Signal. Run with Python 3.11+."""
from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache

def ask(n):
    s=isqrt(n)
    return min(s,n-s*s)

def mode(d,j):
    return 1-Q(1,j//2+5) if d and j>=2*d else Q(3,4)

@lru_cache(None)
def score(r,n):
    return (r**n+(1-r)**n)/4

def replay(d, steps=321):
    w=0
    for n in range(steps+1):
        if n:
            j=ask(n-1)
            if score(mode(d,w),n)<score(mode(d,j),n):
                w=j
        r=mode(d,w)
        s=score(r,n)
        yield w,s,2*(1-score(r,n+1)/s)

def check():
    baseline=list(replay(0))
    assert all(w==0 and d>Q(1,2) for w,_,d in baseline)
    # The first appearance of j>0 is decision j*j+j+1.
    count=0
    for d in (1,2,4,6,8):
        split=2*d*(2*d+1)+1
        rows=list(replay(d))
        assert rows[:split]==baseline[:split]
        assert rows[split][0]==2*d and rows[split]!=baseline[split]
        for n,(w,s,fall) in enumerate(rows):
            assert (fall < Q(2,5))==(n>=split)
            assert 0<fall<=1
            if n:
                assert fall <= rows[n-1][2]
                fresh=ask(n-1)
                # Independently compare every label ever visited.
                top=max(mode(d,j) for j in range(isqrt(n)+1)
                        if j*(j+1)<n or j==0)
                assert top==mode(d,w) or n==1
                assert w in (fresh,rows[n-1][0])
            assert s==score(mode(d,w),n)
            count+=1
    print("PASS",count,"rational rounds across five hidden tails plus",len(baseline),"baseline rounds")
    # The proposal schedule includes every label infinitely often.
    for i in range(64):
        for j in range(64):
            assert ask(j*j+i if i<j else i*i+i+j)==i
    print("PASS 4096 pairing controls")
    for den in range(2,20):
        r=1-Q(1,den)
        for n in range(48):
            a,b,c=[score(r,n+k) for k in range(3)]
            assert b*b<=a*c and b<=r*a and b>0
            if n==0:assert (a,b)==(Q(1,2),Q(1,4))
    print("PASS 864 opening, cap and log-convexity checks")
    # Independent check on the one-step bracket with rational clock factor.
    for k in range(1,14):
        for vi in range(1,8):
            for tick in (Q(3,5),Q(7,8),Q(99,100)):
                for n in range(5):
                    t=2*k*(n+2)
                    c=lambda j:score(Q(vi,8),j)
                    if c(t+1)<=tick*c(t):
                        assert c(t)<=tick**(2*k)*c(t-2*k)
                    else:
                        assert tick**(2*k)*c(t)<=c(t+2*k)
    print("PASS 1365 exact adjacent-tick comparisons")
    # Moving too fast along a single diagonal can erase a good continuum rate.
    for i in range(1,41):
        r=Q(3,4)
        p=Q(99,100)
        weight=Q(1,2**i)
        g=lambda k:(1-weight)*r**k+weight*p**k
        assert g(4*i+1)>Q(4,5)*g(4*i)
        assert 0<=g(i)-r**i<=weight
    print("PASS 40 diagonal contamination controls")
if __name__=="__main__":check()

