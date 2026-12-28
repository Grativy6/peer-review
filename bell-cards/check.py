"""Exact second calculation. Standard library only, Python 3.10+."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
import json

triples = list(product([-1,1], repeat=3))
pairs = list(product(range(3),repeat=2))
def row(t):
    return tuple(t[i]*t[3+j] for i,j in pairs)

target = tuple(Q(-1) if i==j else Q(1,2) for i,j in pairs)

def solve(a):
    # Nine equivalent readings on the exposed face, plus normalization.
    n = len(a[0]) - 1
    m = [list(map(Q,r)) for r in a]
    for j in range(n):
        i = next(i for i in range(j,len(m)) if m[i][j])
        m[i],m[j] = m[j],m[i]
        m[j] = [x/m[j][j] for x in m[j]]
        for i in range(len(m)):
            if i != j:
                m[i] = [x-m[i][j]*y for x,y in zip(m[i],m[j],strict=True)]
    assert all(not any(r) for r in m[n:])
    return [r[-1] for r in m[:n]]

def run():
    # Compute labels by all six oriented Bell sums rather than by a list
    # of the desired winning cards.
    groups = defaultdict(list)
    hist = Counter()
    for x,y in product(triples, repeat=2):
        t=x+y
        terms=[x[i]*y[j]+x[i]*y[k]+x[j]*y[k]-x[j]*y[j]
               for i,j,k in product(range(3), repeat=3) if len({i,j,k})==3]
        assert len(terms)==6 and all(abs(x)==2 for x in terms)
        hist[sum(terms)] += 1
        if min(terms)==2:
            groups[row(t)].append(t)
    assert sum(hist.values())==64 and max(hist)==12 and hist[12]==8
    assert max(k for k in hist if k!=12)==8 and len(groups)==4
    assert all(len(g)==2 and all(i==-j for i,j in zip(*g)) for g in groups.values())
    signs=[3 if i!=j else -2 for i,j in pairs]
    lower=(sum(x*y for x,y in zip(target,signs))-max(hist))/sum(map(abs,signs))
    assert lower==Q(1,8)
    tight=tuple(x-lower if i!=j else x+lower for (i,j),x in zip(pairs,target))
    system=[[1]*4+[1]] + [[r[k] for r in groups]+[tight[k]] for k in range(9)]
    weights=solve(system)
    assert sum(weights)==1 and sorted(weights)==[Q(1,16)]+[Q(5,16)]*3
    # Split the four solved totals over complementary signs in every
    # possible integer way. No use of the proposed one-parameter split.
    tested=0
    by_size={}
    for n in range(1,65):
        if any((n*q).denominator!=1 for q in weights):
            continue
        caps=[int(n*q) for q in weights]
        options=defaultdict(list)
        for first in product(*(range(cap+1) for cap in caps)):
            tested+=1
            pluses=[sum(j if g[0][s]==1 else cap-j for g,cap,j in
                  zip(groups.values(),caps,first,strict=True)) for s in range(3)]
            if pluses!=[n//2]*3:
                continue
            counts={t:c for (u,v),cap,j in zip(groups.values(),caps,first,strict=True)
                    for t,c in ((u,j),(v,cap-j))}
            assert sum(counts.values())==n
            assert all(sum(row(t)[k]*c for t,c in counts.items())==n*tight[k] for k in range(9))
            bob=[sum(c for t,c in counts.items() if t[i]==1) for i in range(3,6)]
            assert len(set(bob))==1
            options[bob[0]].append(counts)
        r=n//16
        assert sorted(options)==list(range(7*r,9*r+1,2))
        assert all(len(v)==1 for v in options.values())
        assert (n//2 in options)==(n%32==0)
        for v,packs in options.items():
            for t,c in packs[0].items():
                j=(v-7*r)//2
                # Compare actual signs with each entry of the displayed deck.
                s=sum(t[:3])
                assert c=={3:j,-3:r-j,-1:2*r+j,1:3*r-j}[s]
        by_size[n]=sorted(options)
    assert sorted(by_size)==[16,32,48,64]
    return dict(scores=dict(sorted(hist.items())), optimum=str(lower),
                weights=sorted(map(str,weights)), splits_checked=tested,
                bob_plus_counts=by_size)
if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print(json.dumps(run(),indent=2))
