"""Finite controls for erasure and the weighted half-cut bound.
Run python3 -B check.py. No third-party dependencies.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product

P=11
EDGES=range(1,9)
ROWS={t:(1,t,t*t,t**3 if t in (4,8) else 0) for t in EDGES}

def check(ok,where):
    if not ok:
        raise ValueError(where)

def channels(x):
    a,b,c,d=x
    return tuple((a+t*(b+t*(c+t*(d if t in (4,8) else 0))))%P for t in EDGES)

def rank(rows):
    pivots={}
    for row in rows:
        v=list(row)
        for i in range(4):
            v[i]%=P
            if v[i]==0:
                continue
            if i in pivots:
                v=[x-v[i]*y for x,y in zip(v,pivots[i])]
            else:
                u=pow(v[i],-1,P)
                pivots[i]=[(x*u)%P for x in v]
                break
    return len(pivots)

def pack(values):
    return sum(v<<(4*i) for i,v in enumerate(values))

def verify_model():
    data=[]
    for x in product(range(P),repeat=4):
        a,b,c,d=x
        y=channels(x)
        lo4=(y[0]-3*y[1]+3*y[2])%P
        lo8=(15*y[0]-35*y[1]+21*y[2])%P
        check(lo4==(a+4*b+16*c)%P,"low question")
        check(5*(y[3]-lo4)%P==d,"leading coefficient")
        check((lo8+8*(y[3]-lo4))%P==y[7],"repair")
        data.append(pack(y))
    check(len(set(data))==len(data)==14641,"source count")
    hist=Counter()
    for mask in range(256):
        kept=[t for t in EDGES if mask&(1<<(t-1))]
        bits=pack([15*int(t in kept) for t in EDGES])
        r=rank(ROWS[t] for t in kept)
        ideal=min(len(kept),4)
        check(ideal-1<=r<=ideal,"uniform bound")
        image=Counter(v&bits for v in data)
        zero=[v for v in data if (v&bits)==0]
        check(len(image)==P**r and len(zero)==P**(4-r),"image and kernel")
        check(set(image.values())=={len(zero)},"all fibers")
        for t in EDGES:
            delta=rank([ROWS[i] for i in kept+[t]])-r
            possibilities={(v>>(4*(t-1)))&15 for v in zero}
            check(len(possibilities)==P**delta,("target",mask,t))
        if mask==119:
            check(r==3 and len(zero)==11,"six retained")
        hist[len(kept),r]+=1
    print("256 masks x",len(data),"inputs =",len(data)*256,"receipt comparisons.")
    print("All 2,048 edge questions agree with the increase in rank.")
    print("Counts by (kept, rank)",sorted(hist.items()))

def costs(weights,ratios):
    # Assign total weight two. Source marginal one.
    left=F(1)
    lower=M=D=F()
    for rate,w in sorted(zip(ratios,weights)):
        w=F(2*w,sum(weights))
        low=min(left,w)
        left-=low
        lower+=low*rate
        M+=w*rate
        D+=w*abs(rate-1)
    check(not left,"half missing")
    short=max(0,1-lower)
    check(short<=D and D<=3*(M-2)+8*short,"half-cut")
    return M-2,short,D

def verify_cuts():
    count=0
    for w in product(range(1,4),repeat=4):
        for a in product(range(3),repeat=4):
            costs(w,a)
            count+=1
    print(count,"scalar splits, including ties and fractional edges.")
    for n in (2,10,100,1000):
        t=F(1,n)
        a=t/(1+t)
        x,p,d=costs([a,1-a,1],[0,1+t,1+t])
        u,q,v=costs([1,1],[1-t/2,1-t/2])
        check(x==t and p==0 and u==-t and q==t/2,"offsets")
        check(d/x==(3+t)/(1+t) and (d+v)/q==(8+4*t)/(1+t),"sharp ratios")

if __name__=="__main__":
    verify_model()
    verify_cuts()
