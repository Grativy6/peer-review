"""Replay paper 8's level-389 odd modular symbols. Standard library only."""
from fractions import Fraction as F
from math import gcd, prod

P = 389
COLS = range(1,195)

def check(ok,msg):
    if not ok:
        raise ValueError(msg)

def add(r,s,q=1):
    for j,v in s.items():
        t=r.get(j,0)+q*v
        if t:
            r[j]=t
        else:
            r.pop(j,None)
    return r

def atom(num,den):
    if den%P==0 or num%P==0:
        return {}
    t=(num*pow(den,-1,P))%P
    return {t:1} if t<=194 else {P-t:-1}

def manin():
    for a,b in [(i,1) for i in range(P)]+[(1,0)]:
        yield add(atom(a,b),atom(-b,a))
        yield add(add(atom(a,b),atom(-a-b,a)),atom(-b,a+b))

def cusp(x,alternate=False):
    # Start at infinity. The alternate continued fraction ends in 1.
    cf=[]
    a,b=x.numerator,x.denominator
    while b:
        q,r=divmod(a,b)
        cf.append(q)
        a,b=b,r
    if alternate:
        cf[-1]-=1
        cf.append(1)
    h,k,u,v=0,1,1,0
    row={}
    for a in cf:
        h,k,u,v=u,v,a*u+h,a*v+k
        det=u*k-h*v
        check(abs(det)==1,"nonadjacent convergents")
        add(row,atom(k*det,v))
    check(F(u,v)==x,"endpoint")
    return row

def hecke(j,alternate=False):
    x=F(1,j)
    row={}
    for y,m in [(x,2),(2*x,1),(x/2,1),((x+1)/2,1)]:
        add(row,cusp(y,alternate),m)
    return row

def reduce_row(r,pivots):
    r=dict(r)
    for j in sorted(pivots):
        if j in r:
            add(r,pivots[j],-r[j])
    return r

def eliminate(rows):
    pivots={}
    for raw in rows:
        r=reduce_row(raw,pivots)
        if r:
            j=min(r)
            pivots[j]={k:F(v,r[j]) for k,v in r.items()}
    return pivots

def solve(pivots,values):
    x=values.copy()
    for j in sorted(pivots,reverse=True):
        x[j]=-sum(c*x[i] for i,c in pivots[j].items() if i!=j)
    return x

def det(m,exact):
    # Two paths. Fraction-free Bareiss with row swaps, ordinary rational elimination.
    a=[list(map(F,row)) for row in m]
    n=len(a)
    s,prev=1,F(1)
    for j in range(n):
        i=next(i for i in range(j,n) if a[i][j])
        if i!=j:
            s=-s
            a[i],a[j]=a[j],a[i]
        p=a[j][j]
        if not exact:
            s*=p
        for i in range(j+1,n):
            z=a[i][j]
            for k in range(j+1,n):
                a[i][k]=(p*a[i][k]-z*a[j][k])/prev if exact else a[i][k]-z/p*a[j][k]
        prev=p
    return s*prev if exact else s

def poly(a,b):
    v=[0]*5
    for j,x in enumerate(a):
        for k,y in enumerate(b):
            v[(j+k)%5]+=x*y
    return tuple(x-v[4] for x in v[:4])

def run():
    raw=list(manin())
    pivots=eliminate(raw)
    free=[i for i in COLS if i not in pivots]
    print("Manin rows",len(raw),"rank",len(pivots),"free",free)
    check(len(raw)==780 and len(free)==32 and 193 in free,"rank")
    order=[i for i in free if i!=193]
    rows=[reduce_row(hecke(t),pivots) for t in order]
    mat=[[r.get(t,0) for t in order] for r in rows]
    volume=det(mat,True)
    print("Hecke block",len(order),"determinant",volume)
    check(abs(volume)==11600 and volume==det(mat,False),"minor")
    sub=eliminate(rows)
    check(len(sub)==31 and set(free)-set(sub)=={193},"scale")
    x=solve(pivots,solve(sub,{193:F(2)}))
    check(len(x)==194 and all(z.denominator==1 for z in x.values()),"integrality")
    val=lambda r:sum(x[j]*v for j,v in r.items())
    check(all(val(r)==0 for r in raw),"Manin")
    for t in COLS:
        for alt in (False,True):
            check(val(hecke(t,alt))==0,("Hecke",t,alt))
            check(val(cusp(F(1,t),alt))==x[t],("coordinate",t))
    # A separate elimination uses ALL Hecke rows first in reverse order.
    reverse=eliminate([hecke(t,True) for t in reversed(COLS)]+raw)
    check(len(reverse)==193,"joint rank")
    y=solve(reverse,{j:F(1) for j in COLS if j not in reverse})
    check(y[193]!=0 and all(y[j]*2==x[j]*y[193] for j in COLS),"joint solution")
    print("All 194 coordinates integral. All rows, alternate paths and reverse elimination agree.")
    def M(a,b):
        r=F(a,b)
        z=val(cusp(r))
        check(z==val(cusp(r,True))==-val(cusp(-r))==val(cusp(r+1)),"cusp checks")
        return int(z)
    eight=[M(a,8) for a in [1,3,5,7]]
    powers={pow(2,r,11):(-r)%5 for r in range(10)}
    bins=[0]*5
    for a in range(44):
        if gcd(a,44)==1:
            bins[powers[a%11]]+=M(a,44)*(1 if a%4==1 else -1)
    print("Cusps /8",eight,"weighted /44",bins)
    check(eight==[1,1,-1,-1] and bins==[-4,0,4,-8,8],"cusp table")
    W=[v//4 for v in bins]
    check(poly([0,0]+W,[3,4,0,-4,-3])==(-5,0,0,0),"Fourier inverse")
    vals=[]
    for base in (8,4):
        z=[(base*j)%10 for j in range(1,5)]
        check(sum(z)==20,"sum of residues")
        vals.append([z[0]-z[3],z[1]-z[2]])
    print("Valuation differences",vals,"determinant",det(vals,True))
    check(vals==[[6,2],[-2,6]] and det(vals,True)==40,"valuation calculation")

if __name__=="__main__":
    run()
