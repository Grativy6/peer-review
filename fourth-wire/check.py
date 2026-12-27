"""Exact audit of the two decks, conditional challenge and counters."""
from fractions import Fraction as F
from itertools import product
from math import prod

BITS = tuple(product(range(2), repeat=4))
GRID = [F(i,16) for i in range(17)]
QUARTER = F(1,4)
RATES = (QUARTER,)*3 + (F(1,8),)
FULL = (1,1,1,1)

def require(test, label):
    if not test:
        raise AssertionError(label)

def margin(i, row):
    return 128*prod(p if bit else 1-p
                    for j,(p,bit) in enumerate(zip(RATES,row)) if i != j)

def completions():
    # Given 1111, solve downward by the number of ones. Each new
    # row is forced by one marginal and its known neighbor. Then test
    # *all* 32 constraints. This does not assume a parity formula.
    cap = min(margin(i,FULL) for i in range(4))
    for t in range(int(cap)+1):
        d = {FULL:t}
        for row in sorted(BITS,key=sum,reverse=True)[1:]:
            j = row.index(0)
            other = row[:j]+(1,)+row[j+1:]
            d[row] = margin(j,row)-d[other]
        if any(n < 0 or F(n).denominator != 1 for n in d.values()):
            continue
        if all(d[r]+d[r[:i]+(1,)+r[i+1:]] == margin(i,r)
               for r in BITS for i in range(4) if not r[i]):
            require(sum(d.values()) == 128, "size")
            yield d

def interpolate(x):
    return {r: (1-x)*LOW[r]+x*HIGH[r] for r in BITS}

def taps(b, zero, one):
    # Counts per 128. Work directly on physical copy outputs.
    rows = dict.fromkeys(BITS,0)
    loss = 0
    for u, fraction, deck in [(0,1-b,zero),(1,b,one)]:
        for (a,c,d,v), n in deck.items():
            raw = (a^u,c^u,d^u)
            q = sorted(raw)[1]^v
            rows[raw+(q,)] += fraction*n
            if q != u:
                loss += fraction*n
    require(sum(rows.values()) == 128, "tap normalization")
    return rows,loss

def light(r):
    return r[-1] == int(len(set(r[:3])) > 1)

def count(rows,predicate):
    return sum(rows[r] for r in BITS if predicate(r))

def two(deck0,deck1):
    target = taps(F(1,2),deck0,deck1)[1]
    left,right = [taps(b,deck0,deck1)[0] for b in (QUARTER,1-QUARTER)]
    delta = lambda f: count(left,f)-count(right,f)
    require(64+delta(lambda r:r[3]) == target, "output baseline")
    require(28+delta(light)/F(2) == target, "two lights")
    return target

def challenge(b):
    # These two machines depend only on the FIRST mix. Keep them
    # unchanged for every subsequent measurement.
    return [(interpolate((1+k*b)/2),interpolate((1+k*(1-b))/2))
            for k in (-1,1)]

def all_counters():
    rows = [taps(QUARTER,w,w)[0] for w in (LOW,HIGH)]
    diffs = [rows[1][r]-rows[0][r] for r in BITS]
    champion = sum(1<<i for i,r in enumerate(BITS) if light(r))
    gaps = {}
    for mask in range(1<<len(BITS)):
        gap = sum(d for i,d in enumerate(diffs) if (mask>>i)&1)
        gaps.setdefault(abs(gap),[]).append(mask)
    require(max(gaps)==4 and set(gaps[4])=={champion,65535^champion}, "optimality")
    require(sum(map(len,gaps.values())) == 65536, "counter coverage")
    print("65,536 counters. Maximum absolute gap 4/128. Two winners, complements.")

if __name__ == "__main__":
    LOW,HIGH = tuple(completions())
    require((LOW[FULL],HIGH[FULL]) == (0,1), "endpoints")
    for row in BITS:
        require(interpolate(QUARTER)[row] == 128*prod(
            p if bit else 1-p for bit,p in zip(row,RATES)), "product")
    print("Two integer completions. Each meets all 32 triple cells.")
    for name,w,expected in [("A",LOW,30),("Product",interpolate(QUARTER),31),("B",HIGH,34)]:
        require(two(w,w) == expected, name)
        for b in GRID:
            obs,loss=taps(b,w,w)
            require(loss==expected, name)
            require(count(obs,light) == 128*b+(1-2*b)*(2*loss+8), "counter")
            require(count(obs,lambda r:r[-1])==128*b+(1-2*b)*loss, "output")
        print(name,expected,"errors per 128")
    for b in GRID:
        obs=[taps(b,w,w)[0] for w in (LOW,HIGH)]
        require((obs[0]==obs[1]) == (b==F(1,2)), "balanced only")
        pair=challenge(b)
        require([two(*p) for p in pair] == [31,33], "opposite decisions")
        for c in GRID:
            a,z=[taps(c,*p)[0] for p in pair]
            require((a==z) == (c==b), "all sixteen columns")
            require(count(a,light)-count(z,light) == 8*(c-b), "second probe")
    print("289 pairs of mixes. 17 indistinguishable first readings, 272 separating changes.")
    all_counters()
