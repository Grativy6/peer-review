"""Independent scalar, size and gauge diagnostics. All comparisons use rationals."""
from fractions import Fraction as F
from itertools import product
from math import prod


def demand(ok, detail):
    if not ok:
        raise ValueError(detail)


def bessel(s):
    # R_k = I_(k+1)(s)/I_k(s), bounded from 0 to 1 at the high order.
    # The positive recurrence reverses order at each step.
    lo,hi = F(0),F(1)
    steps = {}
    for k in reversed(range(1,257)):
        lo,hi = s/(2*(k+1) + s*hi),s/(2*(k+1) + s*lo)
        steps[k] = lo,hi
    for k in range(1,32):
        l,h = steps[k]
        demand(steps[k+1][1] < l <= h < 2*s/(2*s+2*k+1),("ratio",s,k))
        demand(h-l < F(1,10**20), "interval")
    return steps[1]


def signs(edges):
    # A finite abelian control only. Sum over frames explicitly, then
    # independently expand in edge subsets. Exact orthogonality costs.
    n = max(max(edge) for edge in edges)+1
    masks = list(product([0,1],repeat=len(edges)))
    even = [mask for mask in masks if all(sum(b for b,e in zip(mask,edges) if v in e)%2==0
                                         for v in range(n))]
    weights = [sum(m) for m in even if sum(m)]
    rows = list(product([-1,1], repeat=len(edges)))
    rotations = [[h[v]*h[w] for v,w in edges] for h in product([-1,1],repeat=n)]
    costs = []
    for den in (3,8):
        moment = F(0)
        for row in rows:
            direct = F(sum(prod(den+v*r for v,r in zip(row,g)) for g in rotations),
                       len(rotations)*den**len(edges))
            powers = sum(F(prod(v for v,b in zip(row,mask) if b),den**sum(mask)) for mask in even)
            demand(direct == powers, "gauge projection")
            moment += (direct-1)**2
        moment /= len(rows)
        demand(moment == sum(F(1,den**(2*w)) for w in weights),"Parseval")
        costs.append(moment)
    return weights,costs


def main():
    for b in (F(1,32),F(1,2),1,2,4,8,16,32,64,128):
        bessel(F(6*b))
    print("PASS 310 adjacent Bessel ratio bounds with a continued-fraction enclosure")
    shapes = [
        ([(0,1),(1,2),(2,3)],[]),
        ([(0,1),(1,0)],[2]),
        ([(0,1),(1,2),(2,0)],[3]),
        ([(0,1),(1,2),(2,3),(3,0)],[4]),
        ([(0,1),(1,2),(2,3),(3,0),(3,4),(4,5),(5,2)],[4,4,6])]
    for edges,w in shapes:
        found,_=signs(edges)
        demand(sorted(found)==w,"cycle profile")
    print("PASS 5 sign-gauge controls including a tree, a double edge and a triangle")
    for N,L in product(range(4,52),range(5)):
        V=N**3*(L+1)
        K=(N//2)**2*N*(L+1)
        demand(9*K >= V,"disjoint square count")
    print("PASS 240 square-packing counts")
    beta, r, M, layers = 8,512,8,4
    V = M**3*layers
    u = F(4*beta,1+4*beta)**(r-2)
    cap2 = V*(2048*u)**8
    demand(F(435,10**15)**2 < cap2 < F(436,10**15)**2,"example")
    demand(1 > cap2*(229*10**10)**2,"raw cost")
    demand(6*beta-F(r-4,16*11**2)>47,"earlier formula")
    print("PASS beta 8, r 512, V 2048, coefficient between 4.35e-13 and 4.36e-13")


if __name__ == "__main__":
    main()

