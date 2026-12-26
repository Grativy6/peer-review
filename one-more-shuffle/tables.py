"""Bayer & Diaconis, Table 1 and Table 3. Python 3.10+, exact arithmetic."""
from fractions import Fraction as F
from math import comb, factorial

SIZES = (25, 32, 52, 78, 104, 208, 312)


def euler(n):
    """Permutation counts by r = 1 + number of descents, via insertion."""
    row = [0, 1]
    for m in range(2, n + 1):
        row.append(0)
        row = [0] + [r*row[r] + (m + 1 - r)*row[r-1] for r in range(1, m + 1)]
    return row[1:]


def alternating(n, r):
    """Eulerian number via inclusion-exclusion."""
    return sum((-1)**j * comb(n+1, j) * (r-j)**n for j in range(r))


def check(condition):
    if not condition:
        raise ArithmeticError("an exact identity failed")


def distance(n, a, counts):
    # Per arrangement, the GSR numerator for r runs and denominator a**n.
    ways = [comb(a+n-r, n) for r in range(1, n + 1)]
    total, size = a**n, factorial(n)
    check(sum(c * b for c, b in zip(counts, ways)) == total)
    errors = [c*(size*b-total) for c, b in zip(counts, ways)]
    tv = F(sum(map(abs, errors)), 2*size*total)
    last = sum(e > 0 for e in errors)
    check(sum(errors[:last]) == tv*size*total)
    return tv, last


def nearest(q, digits):
    """Nearest decimal with ties excluded by exact remainder checks."""
    unit = 10**digits
    t, u = divmod(q.numerator*unit, q.denominator)
    check(2*u != q.denominator)
    h, l = divmod(t + int(2*u > q.denominator), unit)
    return f"{h}.{l:0{digits}d}"


def main():
    for n in SIZES:
        counts = euler(n)
        check(counts == [alternating(n, r) for r in range(1, n+1)])
        check(counts == counts[::-1] and sum(counts) == factorial(n))
        cells = [distance(n, 2**m, counts) for m in range(1, 11)]
        print(n, *(nearest(t, 3) for t, _ in cells))
        if n == 52:
            for m, (tv, last) in enumerate(cells, 1):
                print(f"  {m:2} shuffles   {nearest(tv, 12)}   maximizing event r <= {last}")
    print("PASS. Both Eulerian calculations, total masses and maximizing events.")


if __name__ == "__main__":
    main()
