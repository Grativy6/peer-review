"""Exact synthetic comparison in sixths of a unit. No hardware I/O."""
from collections import defaultdict
from fractions import Fraction as Q

def autocorr(p):
    return tuple(sum(p[i]*p[i+k] for i in range(3-k)) for k in range(3))

def response(p, width):
    # Convolve a unit rectangular input with the three taps.
    return [sum(v for j,v in enumerate(p) if 0<=i-j<width) for i in range(width+2)]

def run():
    # Enumerate all nonnegative integer triples of sum 1 through 36.
    # The proof for arbitrary nonnegative real taps is separate.
    rows=defaultdict(list)
    count=0
    for d in range(1,37):
        for a in range(d+1):
            for b in range(d-a+1):
                c=d-a-b
                p=(a,b,c)
                hits=[2*max(response(p,k))>=d for k in (1,2,3)]
                assert hits[1:] == [True,True]
                h=a-b+c
                q=(a-c)**2+b*b
                assert hits[0]==(h<=0 or q>=2*b*b)
                rows[autocorr(p)].append((p,h,q,hits[0]))
                count+=1
    collisions=0
    for group in rows.values():
        values=set()
        signed=defaultdict(set)
        for (a,b,c),h,q,hit in group:
            L,H=sorted([b,a+c])
            values.add((L,H,q))
            signed[h<=0].add(hit)
        assert len(values)==1 and all(len(s)==1 for s in signed.values())
        if len({t[-1] for t in group})==2:
            collisions+=1
            # In the ambiguous real region the partner need not be integral.
            assert L<H and H*H<=q<2*L*L
    focus=rows[(33,20,4)]
    assert [p for p,*_ in focus]==[(1,4,4),(2,5,2),(4,4,1)]
    assert count==9138
    print('Integer triples',count,'magnitude classes',len(rows),'opposite decisions',collisions)
    for p,h,q,hit in focus:
        print(p,'one',response(p,1),'two',response(p,2),'signed pilot',str(Q(h,6)),'one hits',hit)
    # The same input and magnitude response can give different readings.
    assert 2*max(response((1,4,4),1)) < 9 and 2*max(response((2,5,2),1)) > 9
if __name__=='__main__':
    if not __debug__: raise SystemExit('Assertions must be enabled')
    run()
