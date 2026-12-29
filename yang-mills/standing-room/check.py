"""Exact finite controls. No Wilson field samples or auxiliary downloads."""
from fractions import Fraction as F
from math import isqrt

def check(test):
    if not test:
        raise ArithmeticError("failed control")

def controls():
    count=0
    for d in range(1,65):
        leak=F(1,2**d)**2
        for n in range(2*d+18):
            current=F(1,2**n)
            measured=current+leak
            later=current/2+leak
            fraction=later/measured
            check((fraction<=F(3,4))==(n<=2*d))
            check((fraction==F(3,4))==(n==2*d))
            if n==2*d+1:
                check(fraction==F(5,6))
            check((later-leak)/(measured-leak)==F(1,2))
            check(4*later-3*measured==leak-current)
            count+=1
    print("PASS",count,"two-mode readings, first failures and centering repairs")
    # An explicitly gapless diagonal heat model. Normalized labels
    # have the same opening norm. On arrival, a larger mode wins.
    top=0
    nchecks=0
    for n in range(1,1025):
        r=isqrt(n-1)
        j=min(r,n-1-r*r)
        if F(top+1,top+2)**n < F(j+1,j+2)**n:
            top=j
        check(top*(top+1)<n and (top+1)*(top+2)>=n)
        check(1-F(top+1,top+2)==F(1,top+2))
        nchecks+=1
    print("PASS",nchecks,"rounds with increasingly slow orthogonal challengers")
    # A pair cancels the slow coordinate. J is the one-tick squared movement.
    count=0
    for p in range(1,33):
        for k in range(1,33):
            a=F(1,2**k)
            eps=F(1,2**p)
            J=lambda x,y:2*eps*x*x+y*y
            before=4*(1+a*a)
            after=(2*a)**2
            check(J(0,2*a)/after==1)
            check(J(0,2*a)/before==a*a/(1+a*a))
            check(J(0,2*a)/before<=J(1,a)/(1+a*a))
            count+=1
    print("PASS",count,"cancellation and scale checks")
    # Check the coefficient and movement estimates in a nonorthogonal family.
    # Embed each v_j as e_j + A*e_common. Distinct inner products equal A^2.
    for r in range(1,25):
        A=F(1,2*r)
        norm2=1+A*A
        check(A*A<=norm2/(2*r))
        for seed in range(1,21):
            coeff=[(j*seed+seed**2+3)%11-5 for j in range(r)]
            total=sum(x*x for x in coeff)+A*A*sum(coeff)**2
            check(all(x*x*norm2<=4*total for x in coeff))
            check((sum(abs(x) for x in coeff)*A)**2*norm2<=total)
    print("PASS 480 nonorthogonal span checks")

if __name__=="__main__":
    controls()
