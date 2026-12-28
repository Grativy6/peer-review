"""Offline finite controls for Review 17. Standard library Python 3.10+."""
from functools import lru_cache
import json

if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def arrow(m, n, i, j):
    return (m >> (i*n+j)) & 1


def levels(m, n):
    """Solve the actual step equations on a spanning tree, then test all edges."""
    y = [2*arrow(m, n, 0, j)-1 for j in range(n)]
    x = [y[0]-(2*arrow(m, n, i, 0)-1) for i in range(n)]
    return all(y[j]-x[i] == 2*arrow(m, n, i, j)-1
               for i in range(n) for j in range(n))


def corner(m, n):
    """Find two disagreements with a common pivot, without using the reader."""
    full = (1 << n)-1
    row = next((i for i in range(n) if (m >> (n*i)) & full not in (0, full)), None)
    rep = ((1 << (n*n))-1)//full
    col = next((j for j in range(n) if (m >> j) & rep not in (0, rep)), None)
    if row is None or col is None:
        return None
    bit = arrow(m, n, row, col)
    j = next(j for j in range(n) if arrow(m, n, row, j) != bit)
    i = next(i for i in range(n) if arrow(m, n, i, col) != bit)
    return (row, col), (row, j), (i, col)


def copies(w, n):
    mask = (1 << n)-1
    rep = ((1 << (n*n))-1)//mask
    by_row = sum(mask << (n*i) for i in range(n) if w >> i & 1)
    return by_row, rep*w


def interview(m, n):
    d = sum(arrow(m, n, i, i) << i for i in range(n))
    r, c = copies(d, n)
    if r == c:
        return (d, None), r
    j = next(j for j in range(1, n) if ((d >> j) ^ d) & 1)
    b = arrow(m, n, 0, j)
    return (d, b), r if b == (d & 1) else c


def connected(s, n):
    groups = list(range(n*2))
    for i in range(n):
        for j in range(n):
            if arrow(s, n, i, j):
                a, b = groups[i], groups[n+j]
                groups = [a if g == b else g for g in groups]
    return len(set(groups)) == 1


def optimum(good, n):
    """Minimax search on all remaining possible squares, no diagonal assumption."""
    @lru_cache(None)
    def tree(left):
        if len(left) < 2:
            return 0
        scores = []
        for p in range(n*n):
            lo = tuple(x for x in left if not x >> p & 1)
            hi = tuple(x for x in left if x >> p & 1)
            if lo and hi:
                scores.append(1 + max(tree(lo), tree(hi)))
        return min(scores)
    return tree(tuple(good))


def small(n):
    count = 1 << (n*n)
    good = []
    for m in range(count):
        valid = levels(m, n)
        witness = corner(m, n)
        assert valid == (witness is None)
        if valid:
            good.append(m)
            assert interview(m, n)[1] == m
        else:
            a, b, c = witness
            assert a[0] == b[0] and a[1] == c[1]
            assert arrow(m, n, *b) == arrow(m, n, *c) != arrow(m, n, *a)
    assert len(good) == (2 << n)-2
    assert set(good) == {m for d in range(1 << n) for m in copies(d, n)}
    wins = []
    for s in range(count):
        separated = len({m & s for m in good}) == len(good)
        assert separated == connected(s, n)
        if separated:
            wins.append(s.bit_count())
    assert min(wins) == 2*n-1
    row = dict(n=n, grids=count, valid=len(good), refuted=count-len(good),
               sheets=count, connected=len(wins), min_fixed=min(wins),
               cheapest_sheets=wins.count(min(wins)))
    if n <= 3:
        row["min_adaptive"] = optimum(good, n)
        assert row["min_adaptive"] == (1 if n == 1 else n+1)
    return row


def seventeen():
    n = 17
    full = (1 << (n*n))-1
    # A directed acyclic orientation with a one-step and a three-step path.
    exception = full ^ 1
    rank_x = [2]+[0]*16
    rank_y = [1]+[3]*16
    assert all((rank_x[i] < rank_y[j]) == bool(arrow(exception, n, i, j))
               for i in range(n) for j in range(n))
    assert levels(full, n) and not levels(exception, n)
    # 289 single-cell collisions on an accepted input.
    for p in range(n*n):
        changed = full ^ (1 << p)
        assert not levels(changed, n)
        assert (changed & ~(1 << p)) == (full & ~(1 << p))
    edge = (1 << n)-1
    sheet = edge | (full//edge)
    assert sheet.bit_count() == 33
    fixed_seen = set()
    costs = {17: 0, 18: 0}
    for d in range(1 << n):
        receipts = set()
        for m in set(copies(d, n)):
            answers, predicted = interview(m, n)
            assert predicted == m and answers[0] == d and answers not in receipts
            receipts.add(answers)
            costs[17 + (answers[1] is not None)] += 1
            assert m & sheet not in fixed_seen
            fixed_seen.add(m & sheet)
    assert costs == {17: 2, 18: 262140} and len(fixed_seen) == 262142
    stripe = copies(sum(1 << i for i in range(0,n,2)), n)[0]
    broken = stripe ^ (1 << n)
    assert levels(stripe,n) and not levels(broken,n)
    assert interview(broken,n) == interview(stripe,n)
    return dict(n=n, generated_valid=len(fixed_seen), adaptive_cost=costs,
                flat_flips=289, dag_false_positive=True,
                same_replies_different_validity=True)


if __name__ == "__main__":
    for width in range(1,5):
        print(json.dumps(small(width), sort_keys=True))
    print(json.dumps(seventeen(), sort_keys=True))
