"""Finite checks of the loss identity, with a fixed directed plan on four switches.
No Wilson data, sampling, physical interpretation or claim of a new spectral gap.
"""
from itertools import product
from fractions import Fraction as Q
from collections import defaultdict

def row(F, weight, j, blocked):
    # Unaveraged mass of each point. C=2 on the unequal-weight control.
    groups = defaultdict(list)
    for x in range(16):
        y=x^(1<<j)
        delta=F[x]-F[y]
        q=(weight[x]+2*weight[y])/3
        g=weight[x]*delta
        groups[x & ~blocked].append((q,g))
    isolated=visible=lost=Q()
    for values in groups.values():
        total=sum(q for q,_ in values)
        mean=sum(g for _,g in values)/total
        visible+=total*mean**2
        isolated+=sum(g*g/q for q,g in values)
        lost+=sum(q*(g/q-mean)**2 for q,g in values)
    assert isolated==visible+lost and 0<=visible<=isolated
    return isolated,visible,lost

def plan(F,w,blocked):
    rows=[row(F,w,j,b) for j,b in enumerate(blocked)]
    return tuple(tuple(z) for z in zip(*rows))

def character(bits):
    return [(-1)**((x&bits).bit_count()) for x in range(16)]

def pair(a,b):
    return [x+y for x,y in zip(character(a),character(b))]

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    F,G=pair(3,12),pair(5,10)
    uniform=[Q(1,16)]*16
    skew=[Q(i,136) for i in range(1,17)]
    # Readers 2 and 4 see their respective predecessor. Readers 1 and 3 see only self.
    first=(14,12,11,3)
    second=(14,13,10,5)
    for f in [F,G]:
        assert sum(f)==0 and sum(a*a for a in f)==32
        for blocks in (first,second):
            assert all((blocks[j]>>k)&1 or (blocks[k]>>j)&1 for j in range(4) for k in range(j))
            solo,vis,hid=plan(f,uniform,blocks)
            assert solo==(4,)*4
            assert sum(vis)==(8 if (f==F)==(blocks==first) else 0)
            print('F' if f==F else 'G', '12/34' if blocks==first else '13/24',
                  'apart',sum(solo),'visible',sum(vis),'lost',sum(hid))
    count=0
    # Each pair may have either direction or neither, giving 3^6 possibilities.
    pairs=[(j,k) for j in range(4) for k in range(j)]
    for directions in product(range(3),repeat=6):
        blocked=[15^(1<<j) for j in range(4)]
        for (j,k),r in zip(pairs,directions):
            if r==1:blocked[j]^=1<<k
            if r==2:blocked[k]^=1<<j
        for f in (F,G,character(15)):
            for w in (uniform,skew):
                solo,v,h=plan(f,w,blocked)
                assert sum(solo)==sum(v)+sum(h)
                if w==uniform:
                    assert sum(v)<=8 if f in (F,G) else sum(v)<=4
                count+=1
    print('PASS',count,'exact comparisons across 729 permissions, three signals and two laws')
