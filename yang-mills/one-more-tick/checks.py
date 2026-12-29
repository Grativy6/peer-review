"""Exact controls, independent of Lean. Python 3.11+. No simulation of Wilson fields."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt,ceil
from pathlib import Path
import re

def must(cond):
    if not cond: raise ArithmeticError("A finite control failed")

def log_interval(x,terms=54):
    # log(x) = 2 atanh((x-1)/(x+1)), x>1. Remaining positive terms
    # are bounded by the geometric series with frozen first denominator.
    z=(x-1)/(x+1)
    must(0<z<1)
    lo=2*sum(z**(2*k+1)/(2*k+1) for k in range(terms))
    return lo,lo+2*z**(2*terms+1)/((2*terms+1)*(1-z*z))

def roots(x):
    unit=10**35
    n=isqrt(x.numerator*unit**2//x.denominator)
    return Q(n,unit),Q(n+1,unit)

def upper_and_lower(k):
    q=2**k
    N=q*q; M=3*N**3
    lo,hi=log_interval(Q(2))
    B=4*k*M
    s=k+1
    old=B+s
    a,b=roots(Q(B*s))
    good=ceil(lo*(old+2*a))
    must(good==ceil(hi*(old+2*b)))
    u,v=log_interval(Q(2*q,2*q-1))
    floor=ceil((roots(B*lo)[0]-roots(v)[1])**2)
    must(floor==ceil((roots(B*hi)[1]-roots(u)[0])**2))
    must(0<floor<=good<old)
    return (q,old,good,floor)

rows=[upper_and_lower(k) for k in range(2,9)]
print("ticks, original, tightened ceiling, necessary minimum")
for row in rows:print(*row)
page=Path(__file__).with_name('explore.html').read_text(encoding='utf8')
for row in rows:
    must(('['+','.join(str(x)+'n' for x in row)+']')in page)

states=list(product((-1,1),repeat=2))
def matrix(b,c,d):
    return [[(1+b*x*u+c*(x*v+y*u)+d*y*v+Q(1,40)*x*y*u*v)/4 for u,v in states]for x,y in states]

def check_block(b,c,d):
    K=matrix(b,c,d)
    for j,(x,y) in enumerate(states):
        must(sum(K[j])==1 and min(K[j])>0)
        must(all(K[j][i]==K[i][j] for i in range(4)))
        must(sum(r*u for r,(u,v) in zip(K[j],states))==b*x+c*y)
        must(sum(r*v for r,(u,v) in zip(K[j],states))==c*x+d*y)
        must(sum(r*u*v for r,(u,v) in zip(K[j],states))==Q(1,40)*x*y)
    must(b*d>c*c and (1-b)*(1-d)>c*c and c*c+d*d==Q(1,64))
    mu=Q(3,4)
    return (mu-b)*(mu-d)>=c*c

# Count and compare the earlier fixed target, one-rate and exact tail tests.
lo,hi=log_interval(Q(4,3))
tally=[0]*4
for j in range(300,750):
    b=Q(j,1000)
    must(check_block(b,Q(0),Q(1,8)))
    verdict=check_block(b,Q(1,10),Q(3,40))
    must(verdict==(10000 <= 675*(750-j)))
    for i in [1,2]:must((b<=1-i*lo)==(b<=1-i*hi))
    flags=[b<=1-2*hi,b<=1-hi,b<=Q(35,48),verdict]
    must(flags==sorted(flags))
    tally=[t+int(x)for t,x in zip(tally,flags)]
print("certified or safe settings across 450 pairs",*tally)
must(tally==[125,413,430,436])

# Powers in a two-mode contraction. At n=0 the discarded square is needed.
count=0
for b,c,d in [(Q(37,50),Q(1,10),Q(3,40)),(Q(7,10),Q(0),Q(1,8))]:
    for x,y in [(1,0),(0,1),(Q(3,5),Q(4,5)),(Q(3,5),-Q(4,5))]:
        v,w,p=x,y,x
        must(x*x+y*y==1 and p*p+y*y==1)
        for n in range(1,41):
            v,w,p=b*v+c*w,c*v+d*w,b*p
            must((v-p)**2+w*w <= (Q(1,4)+(n-1)*Q(1,64))**2)
            count+=1
print(count,"finite-clock checks")

# For two signs with r=e^(2β), one labelled Poisson event detects the
# state, while dropping its tag erases it. Work only with exact zero-event
# probabilities, avoiding evaluation of logarithms or infinite sums.
for r in map(Q,(2,3,9,50,1000)):
    lam=(r-1)/(r+1)
    law={}
    for x,y in states:
        pair=(1+lam*x*y)/4
        absent=1/r if x==y else Q(1)
        for tag,p in [(0,absent),(x,1-absent)]:
            law[x,tag]=law.get((x,tag),0)+p*pair
    def score(key):
        groups={}
        for (x,tag),prob in law.items():
            k=key(tag)
            t,z=groups.get(k,(0,0));groups[k]=(t+prob*x,z+prob)
        return sum(t*t/z for t,z in groups.values()if z)
    must(sum(law.values())==1 and score(lambda t:t)==lam and score(abs)==0)
print("5 exact sign controls. Missing tag erases all prediction.")

