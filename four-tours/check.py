#!/usr/bin/env python3
"""Audit the 3 x 50 examples using Python 3.10+ and exact rational arithmetic.

No downloads, Maple installation or random sampling. With one argument,
also compare the displayed decimals with a local copy of oVolker4.txt.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb
from pathlib import Path
import hashlib
import re
import sys

# Values printed in the two simulation panels, with the split lines joined.
DISPLAY = [
    ("37.100000000000000000", "2.3345235059857504035",
     ".13628697110947870380", "3.3067687905058496760"),
    ("36.975000000000000000", "2.2966007489330834928",
     ".60314182574405871878e-1", "2.9004704808018330414"),
]
OUTPUT_SHA = "bcb9c227dbef5679ac06be11ab3507d934c547f04fa0e0897dd05fe14bd2ffd5"
A = (200, 20, 1092, 674, 19848)
B = (200, -5, 1055, 67, 16127)
N = 2**24


def require(test, reason):
    if not test:
        raise ValueError(reason)


def compare_output(path):
    content = Path(path).read_bytes()
    require(hashlib.sha256(content).hexdigest() == OUTPUT_SHA, "Different source version")
    s = re.sub(r"\\\s*\n", "", content.decode("ascii"))
    rows = re.findall(r"simulating it,\s*200,\s*times is\s*\[([^]]+)\]", s)
    require([tuple(q.strip() for q in row.split(",")) for row in rows[:2]] == DISPLAY,
            "Displayed numbers differ")
    print("PASS. Exact source bytes and first two simulated rows.")


def enclosure(text):
    """One half of the place of the last digit shown, including scientific notation."""
    mantissa, _, exponent = text.partition("e")
    unit = F(10)**(int(exponent or "0") - len(mantissa.split(".")[1]))
    return F(text) - unit/2, F(text) + unit/2


def plus(*intervals):
    return tuple(sum(ns) for ns in zip(*intervals))


def times(*intervals):
    lo = hi = F(1)
    for a, b in intervals:
        corners = lo*a, lo*b, hi*a, hi*b
        lo, hi = min(corners), max(corners)
    return lo, hi


def reconstruct(row, wanted):
    """Use population normalization as in Stat, not an n-1 variance."""
    mean, sd, skew, kurt = map(enclosure, row)
    delta = plus(mean, (-37, -37))
    central = [(1, 1), (0, 0), times(sd, sd),
               times(skew, sd, sd, sd), times(kurt, sd, sd, sd, sd)]
    bounds = []
    for r in range(5):
        terms = []
        for j in range(r+1):
            factor = 200*comb(r, j)
            terms.append(times((factor, factor), central[j], *([delta]*(r-j))))
        lo, hi = plus(*terms)
        require(wanted[r]-1 < lo <= wanted[r] <= hi < wanted[r]+1, "Nonunique integer")
        bounds.append(hi-lo)
    # Invert from the candidate integers, using rational squares for the
    # positive square root and the positive standardized third moment.
    offset = F(wanted[1], 200)
    def central_moment(r):
        return sum(comb(r, j)*(-offset)**(r-j)*F(wanted[j], 200) for j in range(r+1))
    variance = central_moment(2)
    third = central_moment(3)
    require(mean[0] <= 37+offset <= mean[1] and 0 < sd[0], "Mean or sd")
    require(sd[0]**2 <= variance <= sd[1]**2, "Variance")
    require(skew[0] > 0 and third > 0 and
            skew[0]**2 <= third**2/variance**3 <= skew[1]**2, "Skewness")
    require(kurt[0] <= central_moment(4)/variance**2 <= kurt[1], "Kurtosis")
    require(max(bounds) < F(1, 10**12), "Interval unexpectedly wide")
    print("Integer sums around 37:", wanted, "(each interval width < 10^-12)")


def edge(v, w):
    return tuple(sorted((v, w)))


def edges(bits):
    """Bit one keeps the top edge. The other route visits two middle vertices."""
    n = 2*len(bits)+2
    out = {edge((x, y), (x, y+1)) for x in (0, n-1) for y in (0, 1)}
    for x in range(n-1):
        if x%2 == 0:
            for y in (0, 2):
                out.add(edge((x, y), (x+1, y)))
        else:
            kept = 0 if bits[x//2] else 2
            for y in (kept, 1):
                out.add(edge((x, y), (x+1, y)))
            for u in (x, x+1):
                out.add(edge((u, 1), (u, 2-kept)))
    return frozenset(out)


def validate_cycle(E, n):
    adj = {(x, y): set() for x in range(n) for y in range(3)}
    for p, q in E:
        require(sum(abs(u-v) for u, v in zip(p, q)) == 1, "Non-grid edge")
        adj[p].add(q)
        adj[q].add(p)
    require(all(len(row) == 2 for row in adj.values()), "Degree")
    seen = set()
    pending = [(0, 0)]
    while pending:
        p = pending.pop()
        if p not in seen:
            seen.add(p)
            pending.extend(adj[p]-seen)
    require(seen == set(adj), "Disconnected")


def inside(E, n):
    """Flood fill the cells through sides that the tour does not use."""
    cells = set()
    pending = [(0, 0)]
    while pending:
        x, y = pending.pop()
        if (x, y) in cells:
            continue
        cells.add((x, y))
        for side in (0, 1):
            for u, v, p, q in ((x+2*side-1, y, (x+side, y), (x+side, y+1)),
                               (x, y+2*side-1, (x, y+side), (x+1, y+side))):
                if 0 <= u < n-1 and 0 <= v < 2 and edge(p,q) not in E:
                    pending.append((u,v))
    return tuple(sum(j == y for _, j in cells) for y in (0,1))


@lru_cache(None)
def measured(bits):
    n = 2*len(bits)+2
    E = edges(bits)
    validate_cycle(E, n)
    observed = inside(E, n)
    require(observed == (len(bits)+1+sum(bits), 2*len(bits)+1-sum(bits)), "Cell counts")
    return observed


def all_small(n):
    """Independent vertex search. Fix the forced first edge to avoid reversal."""
    start = (0, 0)
    found = set()
    def walk(path, seen):
        x,y = path[-1]
        if len(path) == 3*n:
            if abs(x)+abs(y) == 1:
                found.add(frozenset(edge(p,q) for p,q in zip(path,path[1:]+[start])))
            return
        for u,v in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
            if 0 <= u < n and 0 <= v < 3 and (u,v) not in seen:
                walk(path+[(u,v)],seen|{(u,v)})
    walk([start,(1,0)],{start,(1,0)})
    return found


def verify_geometry():
    for n in range(2, 9):
        words = list(product((0,1), repeat=n//2-1)) if n%2 == 0 else []
        require({edges(w) for w in words} == all_small(n), "Tour list differs")
        for w in words:
            measured(w)
    print("Vertex search and word construction agree on 3 x n for n = 2 through 8.")


def verify_grammar():
    # Rebuild compatibility directly from the four prohibited squares.
    states = list(product((0,1), repeat=2))
    def ok(u,v):
        pairs = list(zip((0,*u,0),(0,*v,0)))
        return all((a,b) not in (((1,1),(1,1)), ((0,0),(0,0)),
                                 ((1,0),(0,1)), ((0,1),(1,0)))
                   for a,b in zip(pairs,pairs[1:]))
    start, solid = (0,0),(1,1)
    paths = Counter({(start,0):1})
    for _ in range(49):
        updated = Counter()
        for (u,k),n in paths.items():
            for v in states[1:]:
                if ok(u,v):
                    updated[v,k+v[0]] += n
        paths = updated
    histogram = {k:n for (u,k),n in paths.items() if ok(u,start)}
    require(histogram == {25+k:comb(24,k) for k in range(25)}, "Grammar distribution")
    require(ok(start,solid) and sum(histogram.values()) == N, "Size")
    return histogram


def word(k):
    return (1,)*k + (0,)*(24-k)


def population():
    grid = verify_grammar()
    target = [F(sum(c*(m-37)**j for m,c in grid.items()), N) for j in range(5)]
    require(target == [1,0,6,0,105], "Uniform moments")
    forged = {word(k):F(w,2240) for k,w in ((3,8),(9,735),(13,1302),(17,195))}
    require(len(forged) == 4 and min(forged.values()) > F(1,N), "Mass")
    for side in (0,1):
        found = [sum(p*(measured(bits)[side]-37)**j for bits,p in forged.items())
                 for j in range(5)]
        require(found == target, "Population mismatch")
    hit = sum(min(p,F(1,N)) for p in forged.values())
    print("Fair and four-tour laws:", target, "total variation",1-hit)
    require(1-hit == 1-F(4,N), "Distance")
    packed = {measured(word(k)):comb(24,k) for k in range(25)}
    require(packed == {(t,74-t):n for t,n in grid.items()}, "Joint histogram")
    print("25 tours also reproduce the entire two-column histogram.")


def words(k):
    for positions in combinations(range(24),k):
        on = set(positions)
        yield tuple(int(i in on) for i in range(24))


def every_size(left,right):
    """Frequency keys are top count minus 37 in both batches."""
    counts = Counter(left)+Counter(right)
    require(all(0 < n <= comb(24,12+x) for x,n in counts.items()), "Insufficient words")
    samples = {}
    for x,n in counts.items():
        stream = words(12+x)
        samples[x] = [next(stream) for _ in range(n)]
    for size in range(len(counts),sum(counts.values())+1):
        todo = size-len(counts)
        batches = ([],[])
        for x,n in counts.items():
            extra = min(todo,n-1)
            chosen = samples[x][:extra+1]+[samples[x][0]]*(n-extra-1)
            cut = left.get(x,0)
            batches[0].extend(chosen[:cut])
            batches[1].extend(chosen[cut:])
            todo -= extra
        require(todo==0 and len(set(batches[0]+batches[1]))==size, "Count mismatch")
        for side,batch in enumerate(batches):
            if not batch:
                continue
            metrics = [measured(w)[side]-37 for w in batch]
            observed = tuple(sum(t**j for t in metrics) for j in range(5))
            require(observed == (A,B)[side], "Empirical mismatch")
    print("Every distinct-tour count from",len(counts),"through",sum(counts.values()),"attained.")


def panels():
    for row,wanted in zip(DISPLAY,(A,B)):
        reconstruct(row,wanted)
    every_size({-9:1,-3:39,-2:7,0:112,2:2,4:39},{})
    every_size({},{7:2,3:44,1:30,0:43,-1:51,-4:30})
    every_size({0:98,-1:9,1:12,-2:7,2:26,-4:29,5:19},
               {0:51,-1:41,1:10,-2:4,2:52,-4:30,5:12})


def main():
    if len(sys.argv)>2:
        raise SystemExit("Usage: python3 -B check.py [oVolker4.txt]")
    if len(sys.argv)==2:
        compare_output(sys.argv[1])
    verify_geometry()
    population()
    panels()
    print("PASS. Exact tests only. No inference about the historical draws.")


if __name__=="__main__":
    main()
