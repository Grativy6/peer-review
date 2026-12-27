"""Finite audit for the Proposition 1.4 follow-up. No packages required."""
from collections import Counter
from fractions import Fraction as F

def require(ok, key):
    if not ok:
        raise ArithmeticError(key)

def plan(eps,p,m):
    # Exact minimal J for this choice of m, with j+m derivatives available.
    if m <= 2*p:
        return None
    delta_max = (1-2*F(p,m))*2*eps/5
    gap = F(1,2)-eps
    j = gap//delta_max
    delta = (gap/(j+1)+delta_max)/2
    eta = (m*delta/(m-2*p)+2*eps/5)/2
    sigma = (2*eta+min(eps-eta/2,m*(eta-delta)/p))/2
    theta = (sigma-2*eta)/8
    return j,delta,eta,sigma,theta

def audit_budgets():
    rows=[]
    for s in range(1,26):
        e=F(s,100)
        for p in [1,2]:
            for m in range(2,41):
                row=plan(e,p,m)
                if m<=2*p:
                    require(row is None,"degree")
                    continue
                j,d,a,b,t=row
                require(0<d<a<1 and 0<b<1 and 0<t,"positive")
                require(2*a+4*t<b and a/2+b<e,"graph")
                require(p*b<=m*(a-d) and F(1,2)<e+d*(j+1),"tail")
                # Check both directions at the integer boundary after clearing denominators.
                require(2*s*(m-2*p)*j <= 5*m*(50-s) < 2*s*(m-2*p)*(j+1),"minimum")
                rows.append((s,p,m,j+m))
                if s==1 and m==2*p+1:
                    print("p, m, J, K",p,m,j,j+m,"delta, eta, sigma, theta",d,a,b,t)
    print(len(rows),"feasible and",25*2*39-len(rows),"excluded on the parameter grid")
    for p in (1,2):
        best=min(k for s,q,m,k in rows if s==1 and q==p)
        print("p",p,"best K in range",best,"at m",[m for s,q,m,k in rows if s==1 and q==p and k==best])

def audit_words():
    pairs=0
    for b in range(1,13):
        Q=2**b
        for j in range(b+1):
            D=2**j
            # Start with any fixed observed cell y. As m varies, x=y+m
            # recovers exactly the original reading y modulo Q.
            y=(3*Q)//7
            out=Counter()
            for m in range(Q):
                x=(y+m)%Q
                require((x-m)%Q==y,"fixed cell")
                shifted=(x-((D+1)*m//D))%Q
                out[(y-shifted)%Q]+=1
                pairs+=1
            require(out==Counter({i:D for i in range(Q//D)}),"block law")
    print(pairs,"word cases. At Q=256, D=16 there are 16 shifts of 16 words each.")

def audit_curve():
    count=0
    for i in range(1,9):
        d=F(1,2**i)
        bound=d*d/(1-d*d)
        errors=[]
        for j in range(-128,129):
            w=F(j,128)
            f=1/(1+d*w)
            errors.append(abs(f-(1-d*w/(1-d*d))))
            require(abs(f-(1-d*w+d*d*w*w))<=2*d**3,"quadratic")
            count+=1
        require(max(errors)==errors[0]==errors[-1]==bound,"affine")
    print(count,"exact chart evaluations.")

if __name__=="__main__":
    audit_budgets()
    audit_words()
    audit_curve()
