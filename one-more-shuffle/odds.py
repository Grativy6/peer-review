"""Certified success bounds for the 26 guesses in Table 2. No sampling."""
from fractions import Fraction as F
from math import comb
from itertools import product
from collections import Counter


def check(condition):
    if not condition:
        raise ArithmeticError("count check failed")


def endpoints(N, a):
    """(alphabet span, first minimum, last maximum, number of words)."""
    yield 1, 1, N, a
    for b in range(2, a+1):
        for l in range(1, N+1):
            for r in range(1, N+1):
                if l < r:
                    c = (b-1)**(N-1+l-r) * b**(r-l-1)
                elif r < l:
                    c = (b-1)**(N-1+r-l) * (b-2)**(l-r-1)
                else:
                    continue
                if c:
                    yield b, l, r, (a+1-b)*c


def test_endpoints():
    for N in range(2, 8):
        for a in range(1, 5):
            brute = Counter()
            for word in product(range(a), repeat=N):
                b = max(word)-min(word)+1
                left = word.index(min(word))+1
                right = N-word[::-1].index(max(word))
                brute[b, left, right] += 1
            check(brute == {(b,l,r): c for b,l,r,c in endpoints(N,a)})


def bound(a):
    n, N, k = 52, 51, 26
    cuts = [comb(N,j) for j in range(N+1)]
    prefix = [0]
    for t in cuts:
        prefix.append(prefix[-1]+t)
    total = 0
    won = 0
    for b, l, r, c in endpoints(N, a):
        total += c
        # Winding and score change only at the two endpoints.
        lo, hi = sorted((l, r))
        mid = prefix[hi]-prefix[lo]
        for weight, step in ((mid, 1 if l < r else -1), (2**N-mid, 0)):
            score = N + l - r + N*step
            wind_cap = b + step
            # At least k+1 cards scoring this high would exceed the budget.
            if (k+1)*(score-1) > 2*n*(wind_cap-1):
                won += c*weight
    check(total == a**N)
    return F(won, total*2**N)


def elementary(a):
    # Given a prefix and a suffix, insist on a zero and a maximal digit.
    n, N = 52, 51
    check(2*a*n < 27*(n-1))
    return 1 - 2*F(2*a-1, 2*a)**N + F(a-1, a)**N


def floor12(p):
    h,r = divmod(p.numerator * 10**12 // p.denominator, 10**12)
    return f"{h}.{r:012d}"


if __name__ == "__main__":
    test_endpoints()
    for m in range(5):
        a = 2**m
        sharp = bound(a)
        check(0 <= sharp <= 1)
        if m <= 3:
            easy = elementary(a)
            check(sharp >= easy)
            print(f"m={m} 52/26 lower bounds, rounded down: simple {floor12(easy)}", end=" ")
        else:
            print("m=4 52/26 lower bound, rounded down:", end=" ")
        print(f"endpoints {floor12(sharp)}")
        if m == 2:
            check(sharp > F(3,4))
    print("PASS. All endpoint counts agree on 2..7 letters in alphabets of size 1..4.")
