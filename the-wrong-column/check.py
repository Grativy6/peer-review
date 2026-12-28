"""Review 19. Python 3.11+. Run with python3 -B check.py. No third-party packages."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, floor, ceil, prod
from pathlib import Path
import json,sys

def coefficient(n,j):
    # Multiply the factors in equation (8), from the first through factor 2j-1.
    return prod(F(2*n-i,2+i) for i in range(2*j-1))

def series(size):
    # Invert (exp X - 1)/X as a formal power series. Constant term is 1.
    b=[F(1)]
    for r in range(1,2*size+1):
        b.append(-sum(b[r-i]/factorial(i+1) for i in range(1,r+1)))
    return [b[2*j]*factorial(2*j) for j in range(1,size+1)]

def row(prefix):
    n=len(prefix)+1
    return F(2*n-1,4*n+2)-sum(coefficient(n,j)*v for j,v in enumerate(prefix,1))

def nearest(t):
    return floor(t+F(1,2))

def routes(s,choices):
    prefix=[]
    for store in choices[:4]:
        v=store(s*row(prefix))
        prefix.append(F(v,s))
    assert len(prefix)==4
    alternate=prefix[:3]+[prefix[1]]
    x=choices[4](s*row(prefix))
    y=choices[5](s*row(alternate))
    return (*[int(q*s) for q in prefix],x,y)

def check():
    if not __debug__:
        raise RuntimeError("please enable assertions")
    exact=series(5)
    assert exact==[F(1,6),-F(1,30),F(1,42),-F(1,30),F(5,66)]
    for n in range(1,6):
        for j in range(1,n+1):
            assert coefficient(n,j)==F(comb(2*n+1,2*j),2*n+1)
        assert row(exact[:n-1])==exact[n-1]
    assert [coefficient(4,j)for j in range(1,5)]==[4,14,F(28,3),1]
    assert row(exact[:3])+exact[2]*(coefficient(4,3)-coefficient(4,4))==F(52,315)
    assert row(exact[:3]+[exact[1]])==exact[4]
    expected=[(17,11038,-5792),(16,10456,-5384),(12,7672,-4208),
              (9,5506,-3404),(10,6088,-3812),(14,8872,-4988)]
    seen=0
    records=[]
    for p in range(1,19):
        s=10**p
        near=routes(s,[nearest]*6)
        _,b,_,d,x,y=near
        assert (b-d,66*x-5*s,66*y-5*s)==expected[(p-1)%6]
        assert y-x==-15*(b-d)
        # With exact inputs independently displayed, aliasing persists.
        assert nearest(s*exact[1])==nearest(s*exact[3])
        states=set()
        for choice in product((floor,ceil),repeat=6):
            a,b,c,d,x,y=routes(s,choice)
            # Integer constraints as used in the Lean statement.
            for num,den,t in [(s,6,a),(3*s-20*a,10,b),(5*s-42*a-70*b,14,c),
                              (7*s-72*a-252*b-168*c,18,d),
                              (9*s-110*a-660*b-924*c-330*d,22,x),
                              (9*s-110*a-660*b-924*c-330*b,22,y)]:
                assert -den<den*t-num<den
            assert (F(x,s)-exact[4])*(F(y,s)-exact[4])<0
            margin=abs(66*x-5*s)-abs(66*y-5*s)
            assert margin>=386
            common=[F(a,s),F(b,s),F(c,s)]
            for store in (floor,ceil):
                assert -16<=store(s*row(common+[F(d+1,s)]))-x<=-14
                assert -1<=store(s*row(common+[F(b,s)]))-y<=1
            states.add((a,b,c,d,x,y,margin))
            seen+=1
        assert len(states)==32   # The second row is already on-grid.
        records.append(dict(places=p,nearest=list(map(str,near)),distinct=len(states),
                            minimum=min(u[-1] for u in states)))
    assert seen==18*64
    assert records[3]['nearest']==['1667','-334','240','-343','841','706']
    assert min(r['minimum'] for r in records)==386
    assert routes(210,[nearest]*6)==(35,-7,5,-7,16,16)
    return dict(exact=list(map(str,exact)),choices=seen,distinct=sum(r['distinct']for r in records),
                sharp_66ths_of_tick=386,decimal=records)

if __name__=='__main__':
    result=check()
    if len(sys.argv)==2:
        with Path(sys.argv[1]).open('x',encoding='utf8') as out:
            json.dump(result,out,indent=2)
            out.write('\n')
    elif len(sys.argv)!=1:
        raise SystemExit('usage: python3 -B check.py [new-results.json]')
    print('PASS. Independent series and recurrence agree through B9.')
    print('Decimal places 1 to 18,',result['choices'],'choices,',result['distinct'],'distinct runs.')
    print('Minimum advantage in 66ths of a tick:',result['sharp_66ths_of_tick'])

