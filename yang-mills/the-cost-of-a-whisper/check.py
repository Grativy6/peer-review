"""Rational and combinatorial controls. No network and no external packages."""
from fractions import Fraction as F
from itertools import product
from math import prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def moments(m, q, narrow=1):
    # Comparison is fixed in q. Only the competitor depends on the fine spacing.
    nodes = [F(j, 2*(m+1)) for j in range(1, m+2)]
    nodes[0] /= narrow
    extra = F(1, 2**q)
    require(0 < extra < nodes[0], "the fast node has to precede the fixed nodes")

    def cardinal(x):
        return [prod((x-y)/(v-y) for y in nodes if y != v) for v in nodes]

    origin, at = cardinal(F(0)), cardinal(extra)
    share = 1/sum(max(F(0), x) for x in origin)
    reference = [share * max(F(0), x) for x in origin]
    changed = [p-share*x for p, x in zip(reference, at)]
    require(all(x >= 0 for x in reference+changed), "negative spectral mass")
    require(sum(reference) == sum(changed)+share == 1, "normalization")
    for k in range(m+2):
        left = sum(x*v**k for x,v in zip(reference, nodes))
        right = sum(x*v**k for x,v in zip(changed, nodes)) + share*extra**k
        expected = 0 if k <= m else share*prod(extra-v for v in nodes)
        require(right-left == expected, ("moment", m, q, narrow, k))
    if narrow == 1:
        require(share == F(1,2**m), "equidistant identity")
    # The extra fine eigenvalue is exactly 1/2. This single component
    # already contributes share/4 to the squared change.
    require(F(1,2)**q == extra, "wrong fine rate")
    return share


def grid(r, side, depth):
    # Fine coordinates x,y,z,t. Spatial directions wrap. Time is open.
    n = r*side
    last = depth*r + 1
    def step(x, d, length=1):
        v = list(x)
        v[d] += length
        if d < 3:
            v[d] %= n
        return tuple(v)
    marks = {}
    all_links = set()
    paths = 0
    for p in product(range(0,n,r),range(0,n,r),range(0,n,r),range(0,last,r)):
        for d in range(4):
            if d == 3 and p[3]+r >= last:
                continue
            paths += 1
            for j in range(r):
                edge = (step(p,d,j),d)
                require(edge not in all_links, "repeated bond")
                all_links.add(edge)
                if 0 < j < r-1:
                    marks[edge] = 0
    require(paths == (4*depth+3)*side**3, "path count")
    require(len(marks) == (r-2)*paths, "private count")
    bad_if_endpoints_marked = 0
    for p in product(range(n),range(n),range(n),range(-1,last+1)):
        for a in range(3):
            for b in range(a+1,4):
                if b == 3 and p[3] == last:
                    continue
                face = ((p,a),(p,b),(step(p,a),b),(step(p,b),a))
                private = [e for e in face if e in marks]
                require(len(private) <= 1, "coupled marked links")
                if private:
                    marks[private[0]] += 1
                bad_if_endpoints_marked += sum(e in all_links for e in face) > 1
    require(set(marks.values()) == {6}, "wrong incidence")
    require(bad_if_endpoints_marked > 0, "negative control failed")
    return len(marks), bad_if_endpoints_marked


def signs(j):
    rho = F(1,2**j)
    k, lam = rho**2, 1-F(1,j*j)
    states = list(product([-1,1], repeat=2))
    pi = {(u,v):(1+rho*u*v)/4 for u,v in states}
    T = {(s,t):k*(s==t)+(1-k+(lam-k)*s[0]*t[0])*pi[t] for s,t in product(states,repeat=2)}
    require(min(T.values())>0 and sum(pi.values())==1 and 0<k<lam<1,"support")
    b = 1/(rho*(lam-k))
    raw2 = F(0)
    for s in states:
        require(sum(T[s,t] for t in states)==1,"row")
        require(sum(T[s,t]*t[0] for t in states)==lam*s[0],"slow mode")
        require(sum(T[s,t]*b*(t[1]-k*s[1]) for t in states)==s[0],"recovery")
        for t in states:
            require(pi[s]*T[s,t]==pi[t]*T[t,s],"balance")
            raw2 += pi[s]*T[s,t]*(b*(t[1]-k*s[1]))**2
    require(raw2 == b**2*(1+k**2-2*k*(rho**2*lam+(1-rho**2)*k)),"raw norm")
    require(raw2 > F(1,rho**2),"too cheap")
    return raw2


def paired(q):
    # The offered companion recovers the reference at physical time one.
    u, v = F(1,4), F(1,2)
    h = v**q
    alpha = (v-u)/(v-h)
    require(alpha*h + (1-alpha)*v == u, "middle reading")
    mix = 4*(alpha*h+(1-alpha)*v)
    twice = 16*(alpha*h**2+(1-alpha)*v**2)
    require(1-2*mix+twice == 16*(u-h)*(v-u)>0, "companion control")
    # Equal individual norms and equal individual autocorrelations
    # do not fix the cross term. Reversing a companion changes it.
    require(1 - 2*4*u + 16*u**2 == 0 and 1 + 2*4*u + 16*u**2 == 4, "phase test")


def main():
    prices = [signs(j) for j in range(2,25)]
    require(all(a<b for a,b in zip(prices,prices[1:])), "price monotonicity")
    print("PASS 23 two-sign chains with exact costs, balance and conditional recovery")
    for q in range(3,65):
        paired(q)
    print("PASS 62 companion checks and sign reversal")
    count = 0
    for m,q,narrow in product(range(1,19), (16,32,64), (1,64,1024)):
        share = moments(m,q,narrow)
        if narrow == 1024 and m == 8:
            require(F(8432,10000) < share < F(8433,10000), "eight readings")
        count += 1
    print("PASS",count,"exact moment pairs including the first discrepancy")
    rows = [grid(*args) for args in product((4,5,6),(2,3),(1,2))]
    print("PASS",len(rows),"spacetime grids,",sum(x for x,_ in rows),
          "marked links and",sum(y for _,y in rows),"collisions if endpoints are kept")


if __name__ == "__main__":
    main()

