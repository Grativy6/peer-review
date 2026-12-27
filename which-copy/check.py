"""Exact finite controls for the two panels. Python 3.10+, no packages."""
from fractions import Fraction as F
from itertools import product
import json


def unit(i):
    t = F(i, 60)
    return ((1 - t*t)/(1 + t*t), 2*t/(1 + t*t))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def act(pairs, x):
    # Matrix units (output, input), all weights 1.
    y = [0] * len(x)
    for i, j in pairs:
        y[i] += x[j]
    return tuple(y)


def check():
    # Coordinates 0..2 are the old copy and 3..5 the extra copy.
    # Squaring the ordinary length-three shifts realizes both first-panel maps.
    old = [(1, 0), (2, 1)]
    both = old + [(4, 3), (5, 4)]
    back = [(4, 3), (2, 4)]
    for shift in [old, both, back]:
        # Distinct source and destination indices certify a partial isometry.
        assert all(len({p[k] for p in shift}) == len(shift) for k in [0, 1])

    def square(s, v):
        return act(s, act(s, v))

    for i in range(6):
        e = tuple(int(k == i) for k in range(6))
        if i < 3:
            assert square(both, e) == square(old, e)
            assert square(back, e) == (0,)*6
        if i == 3:
            assert square(both, e)[5] == square(back, e)[2] == 1

    n = 0
    max_gap = [F(0), F(0)]
    for i, j in product(range(61), repeat=2):
        a, u = unit(i)
        b, v = unit(j)
        x, y = (a, 0, 0, u, 0, 0), (0, 0, b, 0, 0, v)
        assert dot(x, x) == dot(y, y) == 1 and dot(x, y) == 0
        z = dot(square(old, x), y)
        full = dot(square(both, x), y)
        cross = dot(square(back, x), y)
        assert z == a*b and full - z == u*v and cross == u*b
        assert 0 <= full - z <= u <= 1 and 0 <= cross <= u
        if (i, j) == (20, 20):
            assert (full, z, full-z) == (1, F(16,25), F(9,25))
        if (i, j) == (20, 0):
            assert (full-z, cross) == (0, F(3,5))
        max_gap = [max(max_gap[0], full-z), max(max_gap[1], cross)]
        n += 1
    assert n == 61**2 and max_gap == [1, 1]
    return {"slider_pairs": n, "panels": 2, "unit_checks": 2*n,
            "peak_gaps": list(map(str, max_gap)), "default_gap": "9/25",
            "old_target_return_gap": "3/5"}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit('Run without optimization so assertions remain active.')
    print(json.dumps(check(), sort_keys=True))
