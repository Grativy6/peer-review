"""Exact rational controls for a Gaussian pair, signs, and rounding.
No library beyond Python's standard library. No Wilson simulation.
"""
from fractions import Fraction as F
from math import ceil,comb


def need(p, label):
    if not p:
        raise ValueError(label)


def hermite(rho, d, t):
    # Gaussian X,Y with unit variances. Hermite functions normalized to variance 1.
    beta = rho/(1-rho*rho)
    C = 1+rho
    s = 1-t
    covx, covy = s+rho*t, t+rho*s
    V = s*s+t*t+2*rho*s*t
    W = 2*s*t+rho*(s*s+t*t)
    total = V+s*t/beta
    c = covx/total
    need(c*covy==rho, "independent endpoints given Z")
    v = c*covx
    # A and E by projecting along the interpolated Gaussian coordinate.
    R = rho**d
    A = v**d
    E = d*c*c*v**(d-1)
    deriv = -d*v**(d-1)*rho*(1-rho*rho)/covy**2
    need(E == -beta*deriv, "heat derivative")
    pair = c**d * (covx**d + covy**d)
    need(A+R == pair, "two endpoint pairing")
    # Direct Gaussian product identities at the two orientations.
    var = c**(2*d)*(V**d+W**d)/2
    grad = d*c**(2*d)*((s*s+t*t)*V**(d-1)+2*s*t*W**(d-1))/2
    # Independently expand into independent sum and difference modes.
    common = (1+rho)/2
    diff = (1-rho)/2
    def mix(j):
        return c**(2*d)*comb(d,j)*common**(d-j)*(diff*(s-t)**2)**j
    var2 = sum(mix(j) for j in range(0,d+1,2))
    grad2 = sum(mix(j)*(F(d-j,1)/(1+rho)+F(j,1)/(1-rho))
                for j in range(0,d+1,2))
    need((var,grad)==(var2,grad2),"gradient recomputation")
    need(pair**2 <= 2*(1+R)*var, "pairing")
    need(var<=C*grad and 2*grad<=E, "Poincare and orientation budget")
    if d==1:
        need(pair**2==2*(1+R)*var and var==C*grad and 2*grad==E,"exact equality")
        need(C*beta/(1+C*beta)==R, "Gaussian rate")
        # The normalized probe is constant in t.
        need(c/(2*(A+R))==1/(2*(1+rho)),"one function")
        if t!=F(1,2):
            need(c*c*(s*s+t*t)>E/2, "removing one route must break the half cost")
    if d>1 and 0<t<1:
        need(var<C*grad and 2*grad<E,"nonlinear slack")
    need((1+beta*C)*(R**2+R)<=beta*C*(1+R),"integrated comparison")
    return A,E


def rounding(a):
    n,k = ceil(1/a),ceil(2/a)
    need(n<=k<=2*n and 1-a<=a*(k-n), "ceiling")
    # Positive returns. The ratio at 2n dominates all the earlier ones.
    c=lambda i: F(3,5)*F(7,8)**i + F(2,5)*F(1,4)**i
    ratio = c(2*n+1)/c(2*n)
    need(c(k)<=c(n)*ratio**(k-n),"late comparison")
    need(ratio>=c(1),"orientation of log convexity")


def main():
    tests=0
    for rho in (F(1,20), F(1,5), F(1,2), F(7,8), F(999,1000)):
        for d in range(1,9):
            for j in range(33):
                t=F(j,32)
                A,E=hermite(rho,d,t)
                if not j:
                    need(A==1,"left endpoint")
                if j==32:
                    need(A==rho**(2*d),"right endpoint")
                tests+=1
    print("PASS",tests,"exact Gaussian profiles, including 8 Hermite degrees and two directions")
    for i in range(1,129):
        rounding(F(i,97))
    print("PASS 128 upward rounding and two-mode returns")
    for i in range(1,121):
        beta=F(i,1440)
        kappa=2-20*beta
        need(kappa>0 and beta/(kappa+beta)<=F(1,5),"strong range")
    print("PASS 120 scalar size checks with a final cap of 1/5")
    for n in range(2,32):
        for B in (F(1,4),F(3,2),F(n-1)):
            rate=B/(1+B)
            need((1+B)*(1-rate)==1, "normalization")
        need(F(1,5)**n<F(1,n),"strong limit control")
    print("PASS endpoint constants and scale control")


if __name__=="__main__":
    main()

