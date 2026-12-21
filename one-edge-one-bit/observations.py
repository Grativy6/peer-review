"""Independent finite checks, run with Python 3.10+ from this directory."""
from check import pair, neighborhoods
from collections import deque

def distances(g, root):
    d = {root: 0}
    todo = deque([root])
    while todo:
        v = todo.popleft()
        for w in g[v]:
            if w not in d:
                d[w] = d[v] + 1
                todo.append(w)
    assert len(d) == len(g)
    return d

def observations(r):
    closed, cut = pair(r)
    flips = neighborhoods(closed)[1] ^ neighborhoods(cut)[1]
    endpoints = {v for v in closed if closed[v] != cut[v]}
    assert endpoints == {'z3', f's{3*r+1}'}
    observed = []
    regions = []
    for v in closed:
        da, db = distances(closed, v), distances(cut, v)
        a,b = (db[w] for w in endpoints)
        assert (da == db) == (abs(a-b) <= 1)
        if da != db or v not in flips:
            continue
        R = min(a,b)-1
        region = {w for w in closed if da[w] <= R}
        assert all(closed[w] == cut[w] for w in region)
        assert any(closed[w] != cut[w] for w in closed if da[w] == R+1)
        assert (v in neighborhoods(closed)[1]) and (v not in neighborhoods(cut)[1])
        regions.append(region)
        observed.append((v,R,len(region)))
    assert len(observed) == (5 if r % 2 else 10)
    if r == 5:
        assert {k for k,rad,n in observed if (rad,n)==(12,115)} == {'7L','7M','7R','7T'}
        assert all(S == regions[0] for S in regions)
        assert any(k == 's7' and rad == 8 for k,rad,n in observed)
    print(f'r={r:2}   n={len(closed):3}   changed X with same distance row={len(observed):2}')
    if r in [5,6]:
        print('  vertex     last identical radius    vertices in radius')
        for name, R, size in observed:
            print(f'  {name:<8} {R:>15} {size:>22}')

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use Python without -O so that assertions run.')
    for r in range(5, 21):
        observations(r)
