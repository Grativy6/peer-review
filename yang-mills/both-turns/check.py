"""Exact controls for Both Turns. No external Python dependencies."""
from fractions import Fraction as Q
from itertools import product
from random import Random

def check(ok):
    if not ok:
        raise ArithmeticError("control failed")

I=(Q(1),Q(0),Q(0),Q(0))
def unit(i,j,k):
    x,y,z=Q(i,8),Q(j,8),Q(k,8)
    a=x*x+y*y+z*z
    return tuple(w/(1+a) for w in (1-a,2*x,2*y,2*z))

def mul(p,q):
    a,b,c,d=p
    e,f,g,h=q
    return a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e

def inv(p):
    return p[0],-p[1],-p[2],-p[3]

def level(field, row, n):
    """log of slab kernel divided by beta, omitting the fixed right half."""
    def step(x,i):
        return tuple((y+(j==i))%n for j,y in enumerate(x))
    temporal=sum(mul(g,inv(row[e]))[0] for e,g in field.items())
    cost=0
    for x in product(range(n),repeat=3):
        for i,j in [(0,1),(0,2),(1,2)]:
            first=mul(field[x,i],field[step(x,i),j])
            second=mul(field[x,j],field[step(x,j),i])
            cost+=1-mul(first,inv(second))[0]
    return temporal-cost/2

def main():
    rng=Random(215009)
    sample=lambda:unit(*(rng.randrange(-9,10) for _ in range(3)))
    def perturb(x,h):
        return {e:mul(h[e],z) if e in h else z for e,z in x.items()}
    def deficit(x,y,n,h):
        return 2*level(x,y,n)-level(perturb(x,h),y,n)-level(perturb(x,{e:inv(u) for e,u in h.items()}),y,n)
    count=0
    for n in [2,3,4]:
        edges=list(product(product(range(n),repeat=3),range(3)))
        flat={e:I for e in edges}
        for _ in range(10):
            x={e:sample() for e in edges}
            y={e:sample() for e in edges}
            e=rng.choice(edges)
            g=sample()
            check(mul(g,inv(g))==I)
            b2=2*(1-g[0])
            check(deficit(flat,flat,n,{e:g})==3*b2)
            check(deficit(x,y,n,{e:g})<=3*b2)
            h={e:sample() for e in rng.sample(edges,len(edges)//2)}
            check(deficit(x,y,n,h)<=9*sum(2*(1-p[0]) for p in h.values()))
            count+=1
    print("PASS",count,"noncommuting backgrounds, 30 exact flat equalities and 30 collective tests")
    for i,j,k in product(range(1,11),repeat=3):
        q,p,m=Q(i,8),Q(j,8),Q(k,8)
        A=max(Q(1),q/p,q/m)
        check(q*q<=A*A*p*m)
        u,v,w=i-j,j-k,k-i
        t=Q(i+1,k+1)
        check(2*t*abs(v-u)*q <= t*t*(q+A*m)+q*(u-w)**2+A*p*(v-w)**2)
    print("PASS 1000 two-direction comparisons")
    for n in range(1,51):
        r=1-Q(1,n+2)
        # Each label has positive exponential rate, the family has no common rate.
        for j in range(n+1):
            v=1-Q(1,j+2)
            check(v**(n+2)/v**(n+1)<=r<1)
    print("PASS 50 shrinking-horizon controls")
if __name__=="__main__":main()
