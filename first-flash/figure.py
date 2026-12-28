"""Recompute the conditional vertical-step comparison from Fig. 2.
Pass the documented PGM crop as an optional argument to check the six picks.
"""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import sys

# x, nominal solid-curve labels in mV, two inclusive ink spans in pixels.
PICKS = [(220,(300,500),((563,574),(916,923))),
         (408,(300,500),((153,160),(559,565))),
         (520,(500,700),((346,352),(818,825)))]
DIGEST='0f5667ef0fa90de9dc836984bf830666fff515eb2f40717c8039b1b8dec87fb0'

def inspect(file):
    raw=Path(file).read_bytes()
    print('Pinned raster matched',sha256(raw).hexdigest()==DIGEST)
    mag,dimensions,maximum,pixels=raw.split(b'\n',3)
    assert (mag,dimensions,maximum,len(pixels))==(b'P5',b'790 1090',b'255',790*1090)
    for x,_,picks in PICKS:
        def span(col,threshold,chosen):
            center=sum(chosen)//2
            ys=[y for y in range(center-20,center+21) if pixels[y*790+col]<threshold]
            assert ys and ys==list(range(min(ys),max(ys)+1))
            return ys[0],ys[-1]
        assert tuple(span(x,128,s) for s in picks)==picks
        gaps=[]
        for col in range(x-3,x+4):
            for t in (64,128,192):
                s1,s2=(span(col,t,s) for s in picks)
                gaps.append(Q(sum(s2)-sum(s1),2))
        print(x,'span of 21 gap readings in px',float(min(gaps)),float(max(gaps)))

def main():
    gaps=[]
    for x,levels,spans in PICKS:
        assert levels[1]-levels[0]==200
        g=sum(spans[1])-sum(spans[0])
        gaps.append(g)
        # 5 mA over 914 vertical pixels. x scale only labels the cut.
        print('x',x,'Ie ≈',round((x-81)*3.5/647,3),'mA, gap',float(Q(g,2)),
              'px, equivalent R ≈',round(float(Q(200*2*914,5*g)),2),'ohm')
    assert gaps==[702,811,945]
    k=Q(400,min(gaps)+max(gaps))
    residuals=[abs(200-k*x) for x in gaps]
    assert max(residuals)==Q(1800,61) and residuals[0]==residuals[-1]
    print('Best common coefficient',round(float(k*2*914/5),3),'ohm')
    print('Maximum step mismatch',max(residuals),'mV')
    # Worst direction when each endpoint can move ten pixels.
    lo,hi=min(gaps)+40,max(gaps)-40
    print('Conservative lower bound with enlarged intervals',Q(200*(hi-lo),hi+lo),'mV')
if __name__=='__main__':
    if not __debug__: raise SystemExit('Assertions must be enabled')
    if len(sys.argv)>1: inspect(sys.argv[1])
    main()
