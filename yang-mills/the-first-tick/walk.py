"""Integer walk enclosures for the 4D free-curl return, standard library only."""
from math import comb
from fractions import Fraction as F
from functools import lru_cache
import sys
def line(n,x):
    return comb(n,(n-x)//2) if n>=x and (n-x)%2==0 else 0

@lru_cache(None)
def plane(n,x,y):
    # Each axial step is a pair of signs in diagonal coordinates.
    return line(n,x+y)*line(n,abs(x-y))

@lru_cache(None)
def ways(n,k,x):
    # Displacement (x,0,0,k). Interleave two planar walks.
    if n<k+x or (n-k-x)%2: return 0
    return sum(comb(n,j)*plane(j,k,0)*plane(n-j,x,0)
               for j in range(k,n-x+1,2))

def enclose(m,k):
    assert m>0 and m%2==0
    # After m terms the Fourier remainder has magnitude at most p_m(0)/2.
    b=ways(m,0,0)
    den=2*8**m
    z=sum((ways(n,k,0)-ways(n,k,1))*8**(m-n) for n in range(m))
    lo=F(max(0,z-b),den); hi=F(z+b,den)
    return (2*lo)**2,(2*hi)**2
def decimal(x,up=False,places=12):
    n,d=x.numerator,x.denominator
    m=10**places
    v=(n*m+(d-1 if up else 0))//d
    return f'{v//m}.{v%m:0{places}d}'
if __name__=='__main__':
    m=int(sys.argv[1]) if len(sys.argv)>1 else 512
    print('even cutoff',m)
    for k in [0,1,2,3,4,8,16]:
        a,b=enclose(m,k)
        if k==0: assert a<=1<=b
        print(k,decimal(a),decimal(b,True),flush=True)
    print('All intervals rounded outward. Limiting model only.')
