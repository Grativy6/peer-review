"""Finite controls for The Quiet Grid. Exact integers and fractions only."""
from fractions import Fraction as Q
from itertools import combinations, product

def require(b):
    if not b: raise ValueError("A finite check failed")

def grid(r,m):
    N=r*m
    def shift(x,i):
        y=list(x);y[i]=(y[i]+1)%N;return tuple(y)
    used=set()
    private=set()
    for base in product(range(0,N,r),repeat=3):
        for d in range(3):
            x=base
            for t in range(r):
                e=(x,d)
                require(e not in used)
                used.add(e)
                if 1<=t<r-1: private.add(e)
                x=shift(x,d)
    require(len(private)==3*m**3*(r-2) and len(used)==3*m**3*r)
    count=0;all_edges_conflict=0
    for x in product(range(N),repeat=3):
        for i,j in combinations(range(3),2):
            face={(x,i),(x,j),(shift(x,j),i),(shift(x,i),j)}
            require(len(face)==4 and len(face&private)<=1)
            all_edges_conflict+=int(len(face&used)>1)
            count+=1
    require(all_edges_conflict>0)
    return count

def four(j):
    a=Q(1,j);r=a/8;k=r*r;l=1-a*a
    states=list(product([-1,1],repeat=2))
    mass=lambda u,v:(1+r*u*v)/4
    def K(s,t):
        u,v=s;x,y=t
        return ((1-k)+(l-k)*u*x)*mass(x,y)+k*int(s==t)
    for s in states:
        row=[K(s,t) for t in states]
        require(sum(row)==1 and min(row)>0)
        require(all(mass(*s)*K(s,t)==mass(*t)*K(t,s)for t in states))
        mean=lambda f:sum(K(s,t)*f(*t)for t in states)
        u,v=s
        require(mean(lambda x,y:x)==l*u)
        require(mean(lambda x,y:y)==r*(l-k)*u+k*v)
    col=sum(mass(*s)*sum(K(s,t)*t[1]for t in states)**2 for s in states)
    require(col==r*r*l*l+(1-r*r)*k*k and col<=(a/4)**2)
    start={s:Q(s[1]) for s in states}
    for n in range(1,17):
        start={s:sum(K(s,t)*start[t]for t in states)for s in states}
        ac=sum(mass(*s)*s[1]*start[s]for s in states)
        require(ac==r*r*l**n+(1-r*r)*k**n)
    # e > 5/2. A strict violation of prefactor-one rate 1.
    t=1
    while r*r*l**(j*t)<=Q(2,5)**t:t+=1
    return (j,t)

def majority(j):
    # J independent reports about the same hidden sign.
    J=j**4
    # q is the error probability. Count words by Hamming weight.
    p=Q(j+1,2*j)
    term=(1-p)**J; q=term
    for k in range((J-1)//2):
        term=term*Q(J-k,k+1)*p/(1-p)
        q+=term
    require(q<=Q(1,j*j))
    stay=1-Q(1,j*j)
    flip=(1-stay*(1-2*q)**2)/2
    require(flip<=Q(5,2*j*j))
    return (J, int(flip*1000000)+1)

def coin():
    # The fixed bit bias is independent given the environmental sign.
    for den in (2,3,6):
        bias=Q(1,den)
        for J in range(1,7):
            prior=Q(1,2**J)
            rows=list(product([-1,1],repeat=J))
            w={z:Q(1) for z in rows}
            for z in rows:
                for x in z:w[z]*=1+bias*x
            require(prior*sum(w.values())==1)
            require((1-bias**2)**J*prior*sum(1/t for t in w.values())==1)
            for mask in range(1,2**J):
                f=lambda z:sum(x for i,x in enumerate(z) if mask>>i&1)
                m=prior*sum(w[z]*f(z)for z in rows)
                v=prior*sum(w[z]*f(z)**2 for z in rows)
                require(m*m<=(1-(1-bias*bias)**J)*v<=J*bias*bias*v)

def main():
    cases=[(4,2),(4,3),(5,2),(5,3),(6,2),(6,3),(8,2)]
    print("PASS",sum(grid(r,m) for r,m in cases),"spatial plaquettes across",len(cases),"tori")
    coin()
    print("PASS joint reciprocal moments and 360 masked sums")
    print("PASS (inverse spacing, time of a certified rate-one failure)",[four(j) for j in (2,4,8,16,32,64,128)])
    print("PASS (number of reports, ceiling on escape probability in ppm)",[majority(j)for j in (3,5,7,9)])
if __name__=="__main__":main()

