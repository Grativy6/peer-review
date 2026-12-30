"""Review 08, Eight Trials. Python 3.11+. Run with python3 -B check.py."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from collections import Counter
import sys, json, re

HERE = Path(__file__).resolve().parent

def fixture():
    f=json.loads((HERE/'fixture.json').read_text(encoding='utf-8'))
    assert f['id']=='eight-trials-v1' and f['event']=='absolute error <= 1'
    rows=f['trials']
    assert [r['id'] for r in rows]==['T%02d'%i for i in range(1,9)]
    assert all(type(r[k]) is int for r in rows for k in ('prediction','reference','A','B'))
    assert all(r[k] in (25,75) for r in rows for k in 'AB')
    assert [(r['prediction'],r['reference']) for r in rows]==[(12,12),(9,10),(16,18),(11,8),(14,16),(8,7),(17,17),(10,13)]
    return rows

def check_cards(rows):
    def doc(name):return (HERE/name).read_text(encoding='utf-8')
    r1=doc('card-1.txt');r2=doc('card-2.txt')
    assert 'two reports of 25% and two of 75%' in r1 and 'including the endpoints' in r1
    assert [s.split() for s in r1.splitlines() if s.startswith('T0')]==[
        [r['id'],str(r['prediction']),str(r['reference'])] for r in rows]
    assert [s.split() for s in r2.splitlines() if s.startswith('T0')]==[
        [r['id'],str(r['A'])+'%',str(r['B'])+'%'] for r in rows]
    source=''.join(doc('Eight.lean').split())
    assert 'deftrials:ListTrial:=['+','.join('(%d,%d)'%(r['prediction'],r['reference']) for r in rows)+']' in source
    for agent in 'AB':
        bits=','.join(str(r[agent]==75).lower() for r in rows)
        assert 'def'+agent.lower()+':Log:=trials.zip['+bits+']' in source

def scores(p,y):
    """Direct definitions, with neither sorting nor a smoothed probability."""
    assert len(p)==len(y)==8
    groups=[[v for w,v in zip(p,y,strict=True) if w==q] for q in (25,75)]
    assert [len(g) for g in groups]==[4,4]
    lo,hi=map(sum,groups)
    gap=sum(F(len(g),8)*abs(F(sum(g),len(g))-F(q,100)) for g,q in zip(groups,(25,75)))
    loss=sum((F(w,100)-v)**2 for w,v in zip(p,y,strict=True))/8
    return lo,hi,gap,loss

def describe(p,y):
    lo,hi,g,b=scores(p,y)
    return dict(low_hits=lo,high_hits=hi,gap=str(g),brier=str(b),high_minus_low=str(F(hi-lo,4)))

def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    rows=fixture()
    check_cards(rows)
    errors=[abs(r['prediction']-r['reference']) for r in rows]
    y=[int(e<=1) for e in errors]
    assert y==[1,1,0,0,0,1,1,0] and F(sum(errors),8)==F(3,2)
    a,b=([r[k] for r in rows] for k in 'AB')
    assert b==a[-1:]+a[:-1]
    assert scores(a,y)==(1,3,F(0),F(3,16))
    assert scores(b,y)==(3,1,F(1,2),F(7,16))
    assert sum(a)==sum(b)==400
    assert sum(x!=z for x,z in zip(a,b))==4
    # Aggregate control, then the stronger Card 1 constraints.
    all_logs=list(product([25,75],repeat=8))
    balanced=[p for p in all_logs if p.count(75)==4]
    allowed=[p for p in balanced if p[:4].count(75)==2]
    assert list(map(len,(all_logs,balanced,allowed)))==[256,70,36]
    assert tuple(a) in allowed and tuple(b) in allowed
    H=[]; examples={}
    for collection,expected in [(balanced,[1,16,36,16,1]),(allowed,[1,8,18,8,1])]:
        counts=Counter()
        for p in collection:
            lo,hi,g,L=scores(p,y)
            assert lo+hi==4 and g==F(abs(hi-3),4) and L==F(9-2*hi,16)
            assert (g==0)==(hi==3)
            counts[hi]+=1
            if collection is allowed:
                examples.setdefault(hi,list(p))
        assert [counts[i] for i in range(5)]==expected
        H.append(expected)
    outcomes=Counter()
    for p,q in product(allowed,repeat=2):
        g,h=scores(p,y)[2],scores(q,y)[2]
        outcomes['A' if g<h else 'B' if h<g else 'tie']+=1
    assert outcomes=={'A':403,'B':403,'tie':490} and sum(outcomes.values())==1296
    return dict(id='eight-trials-v1',hits=y,accuracy='1/2',mean_confidence='1/2',mean_abs_error='3/2',
        A=describe(a,y),B=describe(b,y),histogram_unblocked=H[0],histogram_card1=H[1],
        joint_cases=dict(outcomes),witnesses=examples)

if __name__=='__main__':
    answer=check()
    if len(sys.argv)==2:
        with Path(sys.argv[1]).open('x',encoding='utf8') as out:
            json.dump(answer,out,indent=1,sort_keys=True)
            out.write('\n')
    elif len(sys.argv)>2:raise SystemExit('usage: python3 -B check.py [new-results.json]')
    print('Card and Lean data matched. Exact comparison over 36 × 36 admissible pairs.')
    print('A',answer['A'])
    print('B',answer['B'])
    print('All pairs',answer['joint_cases'])

