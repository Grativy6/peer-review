"""Independent finite controls. Run with any current Python 3."""
from fractions import Fraction as F
from itertools import product

HALF, RATIO = F(1, 2), F(2, 3)

def require(ok, where):
    if not ok:
        raise ValueError(where)

def late(n):
    radius = HALF**(n+2)
    left, right = HALF-radius, HALF+radius
    for sign in (-1, 1):
        target = HALF + sign * HALF**(n+4)
        lo, hi = target-radius/2, target+radius/2
        require(left < lo < HALF < hi < right, ("next report", n, sign))
        require(lo < target < hi and int(2*target) == (sign+1)//2, ("answer", n, sign))
        for i in range(1, n+1):
            require(HALF-HALF**(i+2) < target < HALF+HALF**(i+2), ("past", n, i))

    k, s, center = 0, F(1), F(0)
    while radius <= s*RATIO:
        k += 1
        s *= RATIO
        center += s if center <= HALF else -s
        require(center-2*s <= left <= right <= center+2*s, ("coverage", n, k))
    require(2*s*RATIO < right-left <= 2*s, ("threshold", n))
    if n == 100:
        require(k == 174, ("100 reports", k))
        # The low 172 bits used by Tape.lean, then the two suffixes.
        prefix = 2026495763046178577618017973414631152360882640695989
        c = F(0)
        for j in range(1, 173):
            plus = (prefix >> (j-1)) & 1
            require(plus == (c <= HALF), ("word", j))
            c += (1 if plus else -1)*RATIO**j
        require(c <= HALF < c+RATIO**173 and c+RATIO**173-RATIO**174 == center, "early")
        for j,d in enumerate((-1,1,1,1),173):
            c += d*RATIO**j
            require(abs(c-HALF)+radius <= 2*RATIO**j, ("plan", j))
        require(4*RATIO**177 < right-left, "ceiling")
        # For THIS displayed prefix, neither next sign covers the whole report.
        for new in (center+s*RATIO, center-s*RATIO):
            require(new-2*s*RATIO > left or right > new+2*s*RATIO, "extension")
    return k

def enumerate_depth(k):
    # Direct summation of all words, independent of the midpoint rule.
    weights = [RATIO**j for j in range(1, k+1)]
    centers = sorted(sum(t*d for t, d in zip(weights, word))
                     for word in product((-1, 1), repeat=k))
    radius = 2*weights[-1]
    require(centers[0]-radius == -2 and centers[-1]+radius == 2, ("span", k))
    overlap = min(a+radius-(b-radius) for a,b in zip(centers, centers[1:]))
    require(overlap == radius and centers[1]-centers[0] == radius, ("gap", k))
    # A slightly wider window at the left edge must defeat every word.
    l, r = -2 + radius*F(7,8), -2 + radius*F(17,8)
    require(-2 <= l and r <= 2 and r-l > overlap, ("witness width", k))
    require(all(l < c-radius or r > c+radius for c in centers), ("witness", k))
    return len(centers)

if __name__ == "__main__":
    counts = [late(n) for n in range(1, 201)]
    print("200 report counts, 400 continuations,",sum(counts),"signed prefix tests.")
    print("At 100 reports,",counts[99],"safe digits. Neither next sign covers the full report after this prefix.")
    print("Same 172 signs. Swapping +- for -+++ on a new tape reaches the ceiling of 176.")
    print(sum(map(enumerate_depth, range(1,13))),"words through length 12. All minimum overlaps and failing windows verified.")
