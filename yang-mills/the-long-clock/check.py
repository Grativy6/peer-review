"""Exact finite controls and an independent Fourier quadrature. Standard library only."""
from fractions import Fraction as Q
from math import ceil,cos,cosh,exp,expm1,fsum,pi,sin,sinh,sqrt


def require(ok, name):
    if not ok:
        raise ArithmeticError(name)


def clocks(a):
    c = lambda j: Q(1,4)*Q(3,4)**j + Q(3,4)*Q(31,32)**j
    k = ceil(1/a)
    for w in (2,4,5):
        errors = c(ceil(w/a))-c(w*k)
        require(0<=errors<=w*a*c(k), "rounding")
    h=c(2*k)
    r=c(2*k+1)
    require(0<h-r<=a*c(k), "one tick")
    for j in (0,1,3,7,11,19):
        ref=2*(h-c(2*k+2*j))
        require(0<=ref<=4*j*a*c(k), "pin limit")
    require(2*(h-c(4*k))>0, "reference motion")


def pin(p):
    # A stationary symmetric two-state chain. Given the anchor, both
    # marginals put probability p on the positive endpoint. Try the
    # upper and lower Frechet couplings as well as the independent arms.
    need=2*(1-(2*p-1)**2)
    for joint in (p*p,p,max(0,2*p-1)):
        measured=8*(p-joint)
        require(0<=measured<=2*need, "pinned update")
        require(measured==need if joint==p*p else True,"independent resampling")
        if joint>=p*p:
            require(measured<=need,"nonnegative residual covariance")
        if p==Q(1,2) and not joint:
            require(measured==2*need,"sharp upper factor")


def rate(x,b):
    return 2*b*sinh(x)/sqrt(1+2*b*cosh(x)+(b*sinh(x))**2)


def quad(x,b,n=16384):
    # Direct normal-mode integral on the stationary infinite time chain.
    q=exp(-x)
    def sample(i):
        s=sin(pi*(i+.5)/n)
        den=(1-q)**2+4*q*s*s
        spectrum=(1-q*q)/den
        freq2=den/q
        response=2*b*freq2/(2+b*freq2)
        return response*spectrum
    return fsum(sample(i) for i in range(n))/n


def pair(x,b):
    r=exp(-x)
    return (1+r)*b/(b+2/expm1(x))+(1-r)*b/(b+2*r/(1+r))


def main():
    for i in range(1,130):
        clocks(Q(i,97))
        pin(Q(i-1,128))
    print("PASS 129 rational ladder tests and 129 two-state pin tests")
    for n in range(1,75):
        z=Q(n,3)
        k=ceil(z/4)+1
        require(32*k+2*z*z/k<=64+16*z,"width cost")
    print("PASS 74 block optimization controls")
    count=0
    for m in (.25,1,3):
        for n in (2,4,8,16,32,64,128):
            a=1/n
            for t in (.25,1,4):
                for b in (t/a,t/(a*a)):
                    y=rate(a*m,b)
                    require(abs(quad(a*m,b)-y)<1.e-10,"oscillator quadrature")
                    require(0<y<=min(2,(64+16*sqrt(b))*(1-exp(-a*m))),"slab estimate")
                    require(0<pair(a*m,b)<=2,"pair value")
                    count+=1
    print("PASS",count,"Fourier comparisons with absolute tolerance 1e-10")
    for m in (.25,1,3):
        for t in (.25,1,4):
            a=2.**-30
            require(abs(rate(m*a,t/a)/sqrt(a)-m*sqrt(2*t))<1.e-6,"short asymptotic")
            require(abs(rate(m*a,t/a**2)-2*m/sqrt(2/t+m*m))<1.e-9,"long asymptotic")
            require(abs(pair(m*a,t/a)-2*t*m/(2+t*m))<1.e-7,"isolated pair")
    print("PASS 9 comparisons with the three limiting formulas")
    print("n      pair short    slab short    slab long      reference    m=t=A=1")
    for n in (2,6,10,14,18,22):
        a=2.**-n
        print("%-4d %12.7f %12.7f %12.7f %12.7f"%(n,pair(a,1/a),rate(a,1/a),rate(a,1/a**2),2*(1-exp(-2))))


if __name__=="__main__":
    main()

