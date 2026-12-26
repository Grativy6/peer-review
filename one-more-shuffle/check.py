"""Exact, finite cross-check of the card-trick proof. Standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial


def check(test):
    if not test:
        raise ArithmeticError("finite check failed")


def riffles(n):
    # A binary word specifies the packet for each successive output card.
    # List the physical interleavings, including empty cuts, with multiplicity.
    ways = Counter()
    for bits in product((0, 1), repeat=n):
        packets = (iter(range(bits.count(0))), iter(range(bits.count(0), n)))
        ways[tuple(next(packets[b]) for b in bits)] += 1
    return ways


def anchor(deck, t):
    i = deck[t]
    return tuple((c-i) % len(deck) for c in deck[t+1:] + deck[:t])


def distribution(n, last):
    # Compare all n! decks after m repeated binary riffles, then all n choices
    # of the marked card, against one ordinary shuffled (n-1)-card deck.
    decks = list(permutations(range(n)))
    runs = {p: 1+sum(p.index(i)>p.index(i+1) for i in range(n-1)) for p in decks}
    masks = riffles(n)
    counts = Counter({tuple(range(n)): 1})
    for m in range(last+1):
        a = 2**m
        check(sum(counts.values()) == a**n)
        reduced = Counter()
        for p in decks:
            check(counts[p] == comb(a+n-runs[p], n))
            if counts[p]:
                for t in range(n):
                    reduced[anchor(p,t)] += counts[p]
        yield a, reduced
        if m < last:
            nxt = Counter()
            for p, c in counts.items():
                for order, v in masks.items():
                    nxt[tuple(p[j] for j in order)] += c*v
            counts = nxt


def inspect(p):
    """Trace actual clockwise distances from each card, with 0 on top."""
    deck = (0,)+p
    n = len(deck)
    ds = []
    for i in range(n):
        j, d = deck.index(i), 1
        while deck[(j+d) % n] != (i+1) % n:
            d += 1
        ds.append(d)
    w, r = divmod(sum(ds), n)
    s = tuple(ds[i-1]+ds[i]-1 for i in range(n))
    check(r == 0 and sum(s) == n*(2*w-1))
    tied, higher = s.count(s[0]), sum(z>s[0] for z in s)
    h = [F(max(0,min(tied,k-higher)),tied) for k in range(n)]
    return w, s, h


def turn(p, j):
    # Move 0 behind j cards, then rotate to bring 0 to the top.
    return p[j:]+p[:j]


def undo(p):
    n = len(p)+1
    return tuple(n-x for x in p[::-1])


def verify(n, last):
    N, D = n-1, n-2
    info = {p:inspect(p) for p in permutations(range(1,n))}
    laws = list(distribution(n,last))
    for a, full in laws:
        check(all(full[p] == n*a*comb(a+N-v[0],N) for p,v in info.items()))
    witnesses = 0
    for j in range(N+1):
        A = [[F(0)]*n for _ in range(n)]
        scores = [[F(0)]*n for _ in range(n)]
        for p,(w,s,h) in info.items():
            y = turn(p,j)
            z,t,f = info[y]
            l,r = p.index(1)+1,p.index(N)+1
            step = int(l<=j)-int(r<=j)
            check(z-w == step and t[0] == N+l-r+N*step)
            check(turn(undo(y),j) == undo(p) and turn(y[::-1],j) == p[::-1])
            check(info[undo(y)] == (z, t[:1]+t[:0:-1], f))
            check(info[y[::-1]][0] == n-z)
            if step == 1:
                check(max(t[i]-s[i] for i in range(1,n)) <= N)
                check(all(f[k] >= h[k] for k in range(n)))
            for k in range(1,n):
                scores[w][k] += f[k]
                if (k+1)*(t[0]-1) > 2*n*(z-1):
                    check(f[k] == 1)
                if step == 1:
                    A[w][k] += f[k]-h[k]
                check(f[k]+info[y[::-1]][2][n-k] == 1)
            witnesses += 1
        for k in range(1,n):
            check(all(A[w][k] == A[N-w][n-k] for w in range(1,N)))
            check((A[1][k]>0) == (n>=4 and 0<j<N))
            for a,full in laws:
                direct = sum(scores[w][k]*comb(a+N-w,N) for w in range(1,n)) / a**N
                grouped = F(k,n) + sum(A[w][k]*comb(a+D-w,D) for w in range(1,N)) / a**N
                check(direct == grouped)
                if n==4 and k==2 and j in (1,2):
                    check(direct == F(1,2)+F(1,2*a))
        if (n,j) in ((4,1),(6,2)):
            print(f"n={n} k={n//2} j={j}   A =", *(A[w][n//2] for w in range(1,N)))
    check(witnesses == n*factorial(N))
    print(f"n={n}   {witnesses} anchored deck/slot pairs, all k, m=0..{last}")


if __name__ == "__main__":
    for size in range(3,8):
        verify(size,3)
    print("PASS. Repeated binary shuffles, anchored laws, ranks, ties, pairing and reflection.")
