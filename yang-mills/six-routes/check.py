"""Exact quaternion and arithmetic controls, plus a floating-point timing diagnostic."""
from itertools import product,combinations
from fractions import Fraction as F
from math import sqrt,pi,sin,cos,exp,expm1

def need(c,m):
    if not c:
        raise ValueError(m)

def dot(a,b):
    return sum(u*v for u,v in zip(a,b))

# Unit quaternions with all four coordinates doubled.
def mul(u,v):
    a,b,c,d=u
    e,f,g,h=v
    p=(a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
    need(all(i%2==0 for i in p),"not a binary tetrahedral product")
    return tuple(i//2 for i in p)

def neg(u):
    return tuple(-x for x in u)

one=(2,0,0,0)
I,J,K=(0,2,0,0),(0,0,2,0),(0,0,0,2)
group=[g for b in (one,I,J,K)for g in (b,neg(b))]+list(product((-1,1),repeat=4))
edges=list(combinations(range(6),2))
flags=(0,1,2,4,3,5)

def routes(a,b,c):
    return (one,a,b,c,mul(a,b),mul(a,c))

def signals(a,b,c):
    v=routes(a,b,c)
    return [dot(v[i],v[j])for i,j in edges]  # in units of 1/4

def geometry():
    need(len(group)==len(set(group))==24,"order")
    for x,y in product(group,repeat=2):
        need(mul(x,y)in group and dot(x,y)==2*mul(x,(y[0],-y[1],-y[2],-y[3]))[0],"trace")
    need(len(set(flags))==6,"seam charges")
    minima=240
    groupTotals=[0]*len(edges)
    for a,b,c in product(group,repeat=3):
        u=signals(a,b,c)
        sq=sum(v*v for v in u)
        need(2*sq>=3*16,"frame")
        minima=min(minima,sq)
        for k,v in enumerate(u):
            groupTotals[k]+=v*v
        for j in range(3):
            signs=signals(*[neg(v) if k==j else v for k,v in enumerate((a,b,c))])
            for (p,q),v,w in zip(edges,u,signs):
                need(w==(-v if (flags[p]^flags[q])&(1<<j) else v),"seam parity")
    need(all(4*t==16*24**3 for t in groupTotals),"ensemble mean")
    need((I[0],J[0],mul(I,J)[0])==(0,0,0) and K==mul(I,J),"old traces")
    need(max(signals(I,J,K))==4 and min(signals(I,J,K))==-4,"new pair")
    print("PASS 13,824 triples, 15 comparisons, three seams, minimum sampled off-diagonal sum",
          F(minima,16), "and each fixed pair mean square 1/4")

def arithmetic():
    for m in range(2,402):
        a=F(1,m)
        n=m*m
        beta=m**6
        for S in (80,121,124):
            price=a*beta/(480*n*n*S)-a
            need(price==F(m,480*S)-a and price>=F(m,60000)-a,"cost line")
            need(2*480*n*n*S/(a*beta)<=F(120000,m),"edge line")
    need(F(101,100)**100>=F(27,10) and F(9,10)*F(27,10)**29>=10*27**8,"exp checks")
    for i in range(1,101):
        e=F(i,1000)
        d=F(3,4)
        need((1+e*e)/(d-2*e)**2>1/d**2,"motion budget")
    print("PASS rational cost and energy bounds, exponential and update checks")

def gaussian(m,a,tau):
    # Position x in a stationary two-coordinate Gaussian oscillator.
    # Motion on the sum and difference coordinates has different frequencies.
    r=exp(-m*a)
    slow=sqrt(tau*expm1(m*a)/a)
    fast=sqrt(tau*(exp(m*a)+1)/a)
    def sinc(z):
        return sin(z)/z if z else 1.
    fixed=(1+r)*(1-cos(slow))+(1-r)*(1-cos(fast))
    random=(1+r)*(1-sinc(sqrt(3)*slow))+(1-r)*(1-sinc(sqrt(3)*fast))
    return fixed,random

def diagnostic():
    for n in (2,10,1000,1000000):
        a=1/n
        for m in (0.1,1,3,a):
            cost=a/expm1(m*a)
            need(1/m-a-1e-9<=cost<=1/m+1e-9,"price")
            for tau in (0.01,1,4*pi*pi):
                f,g=gaussian(m,a,tau)
                need(0<=f<=4 and 0<=g<=4,"flight")
    f,g=gaussian(1,1e-6,4*pi*pi)
    need(f<3e-6 and g>1.9,"timing control")
    print("PASS floating-point Gaussian timing control, squared motion",format(f,'.6g'),format(g,'.6g'))

if __name__=='__main__':
    geometry()
    arithmetic()
    diagnostic()

