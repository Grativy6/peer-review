"""Off with which row? Python 3.11+ standard library. Run python3 -B check.py."""
from fractions import Fraction as Q
from itertools import product, permutations
from math import comb
from functools import cache
from pathlib import Path
import json, sys

# The constant is on the left of the equality, as in the 1866 paper.
P151 = [[-2,-1,-1,-4],[-1,-2,-1,-6],[-1,-1,2,4],[2,1,-3,-8]]
P152 = [[2,-1,2,1,-3],[1,2,1,-1,2],[1,-1,-2,-1,-1],
        [2,1,-1,-2,-1],[1,-2,-1,-1,2]]
P155 = [r+[z] for r,z in zip(P152[1:]+P152[:1],[2,-4,-6,4,-8])]
SMALL = [[5,2,-3,3],[3,-1,-2,7],[2,3,1,-12]]
SEVEN = [[3,6,1,7,1,2,2],[5,5,6,1,2,1,6],[6,5,1,2,3,2,4],
         [3,1,2,3,4,2,2],[7,2,3,4,5,5,4],[2,6,1,4,4,1,2],[2,7,6,3,4,7,1]]

def det(a):
    """Independent exact determinant by pivoted elimination over the rationals."""
    m=[list(map(Q,r)) for r in a]
    d=Q(1)
    for j in range(len(m)):
        k=next((t for t in range(j,len(m)) if m[t][j]),None)
        if k is None:
            return 0
        if k!=j:
            m[k],m[j]=m[j],m[k]
            d=-d
        d*=m[j][j]
        for i in range(j+1,len(m)):
            r=m[i][j]/m[j][j]
            if r:
                for h in range(j+1,len(m)):
                    m[i][h]-=r*m[j][h]
    assert d.denominator==1
    return int(d)

def minor(a,i,j,k):
    return det([r[j:j+k] for r in a[i:i+k]])

def condense(a, audit=True):
    """Record every completed layer. Stop before any zero division."""
    layers=[a]
    divisors=[]
    while len(layers[-1])>1:
        u=layers[-1]
        v=[]
        for i,(top,bot) in enumerate(zip(u,u[1:])):
            row=[]
            for j in range(len(top)-1):
                num=top[j]*bot[j+1]-top[j+1]*bot[j]
                den=1
                if len(layers)>=2:
                    den=layers[-2][i+1][j+1]
                    divisors.append(den)
                    if den==0:
                        assert num==0
                        return layers,divisors,(len(layers)-1,i+1,j+1)
                q,r=divmod(num,den)
                assert r==0
                if audit:
                    assert q==minor(a,i,j,len(layers)+1)
                row.append(q)
            v.append(row)
        layers.append(v)
    return layers,divisors,None

def substitute(m,x,end):
    assert end in ('T','B')
    return [r[1:-1]+[r[-1]+r[0]*x] for r in (m[1:] if end=='T' else m[:-1])]

def replay_print():
    blocks,_,stop=condense(P151)
    assert not stop and blocks[1:]==[[[3,-1,2],[-1,-5,8],[1,1,-4]],[[8,-2],[-4,6]],[[-8]]]
    left,_,stop=condense(P152)
    assert stop==(3,1,1)
    assert left[1]==[[5,-5,-3,-1],[-3,-3,-3,3],[3,3,3,-1],[-5,-3,-1,-5]]
    assert left[2]==[[-15,6,12],[0,0,6],[6,-6,8]]
    num=[left[1][0][j]*left[1][1][j+1]-left[1][0][j+1]*left[1][1][j] for j in range(3)]
    assert num==[-30,6,-12] and P152[1][1:-1]==[2,1,-1]
    right,_,stop=condense(P152[1:]+P152[:1])
    assert not stop and right[1:]==[[[-3,-3,-3,3],[3,3,3,-1],[-5,-3,-1,-5],[3,-5,1,1]],
                                   [[0,0,6],[6,-6,8],[-17,8,-4]],[[0,12],[18,40]],[[36]]]
    assert det(P152)==36
    pairs=[]
    for data,solution in [(P155,[2,1,-1,1,-2]),(SMALL,[1,2,4])]:
        m=data
        assert all(sum(v*w for v,w in zip(r,solution))+r[-1]==0 for r in data)
        for x in solution:
            t,_,stop=condense(m)
            assert not stop
            s,u=t[-1][0]
            assert s and (-1)**len(m)*u==s*x
            pairs.append([s,u])
            m=substitute(m,x,'B')
    assert pairs==[[36,-72],[12,12],[6,6],[3,3],[2,4],[-22,22],[-7,-14],[-3,12]]
    sub=substitute(P155,2,'B')
    assert [r[-2:]for r in sub]==[[2,4],[-1,-2],[-1,-2],[2,6]]
    assert [r[-1]for r in condense(sub)[0][1]]==[0,0,-2]
    # Carry only the conflicting prose value through the last two updates.
    def resulting_t(entry):
        lower=(-entry)//(-1)
        return (6*lower)//(-1)
    assert resulting_t(-2)==12 and resulting_t(2)==-12
    return dict(p151=-8,p152_raw=num,p152_corrected=left[2][0],
                rotated=36,p155_final_pairs=pairs,prose_sign_y=-1,table_sign_y=1)

def twins(n):
    assert n>=4
    m=[[comb(i+j,i) for j in range(n)] for i in range(n-2)]
    m[-1][0]=3
    for key in 'AB':
        first=m[0][:];last=m[-1][:]
        first[0 if key=='A' else 1]+=1
        last[0]-=2 if key=='A' else 1
        if key=='A':
            last[1]+=1
        coeff=[first]+m+[last]
        sol=[1,1]+list(range(2,n))
        yield key,[row+[-sum(x*v for x,v in zip(sol,row))]for row in coeff],sol

def survey(M,sol):
    n=len(M)
    full,div,z=condense(M)
    assert z is None and full[-1]==[[(-1)**n,1]]
    assert len(div)==sum((n-k-1)*(n-k) for k in range(1,n-1)) and all(div)
    assert all(sum(x*v for x,v in zip(sol,r))+r[-1]==0 for r in M)
    @cache
    def block(t,i):
        # Rebuild the residual directly from the original rows and solved prefix.
        return [r[t:-1]+[r[-1]+sum(r[j]*sol[j] for j in range(t))] for r in M[i:i+n-t]]
    @cache
    def pair(t,i):
        m=block(t,i)
        layers,_,stop=condense(m)
        assert not stop
        s,u=layers[-1][0]
        assert s==full[n-t-1][i][t]
        assert u==(-1)**(n-t)*s*sol[t]
        if 0<i<t:assert s
        return [s,u]
    # Check every interval, even those unreachable by successful histories.
    for t in range(n):
        for i in range(t+1):
            pair(t,i)
    routes={};good=0
    for path in product('TB',repeat=n-1):
        i=0
        trace=[pair(0,0)]
        for t,end in enumerate(path):
            after=substitute(block(t,i),sol[t],end)
            i+=int(end=='T')
            assert after==block(t+1,i)
            trace.append(pair(t+1,i))
            if not trace[-1][0]:
                assert trace[-1]==[0,0]
                break
        passed=len(trace)==n and bool(trace[-1][0])
        good+=passed
        routes[''.join(path)]=dict(success=passed,pairs=trace)
    assert len(routes)==2**(n-1) and good==2**(n-3)
    return dict(divisors=div,terminal=full[-1][0],pivots=[pair(1,0)[0],pair(1,1)[0]],
                rows=[-r[-1]for r in M],cols=list(map(sum,zip(*M)))[:-1],solution=sol,
                total=len(routes),good=good,routes=routes)

def check_pairs():
    counts={};demo={}
    for n in range(4,11):
        data={}
        for key,m,sol in twins(n):
            row=survey(m,sol)
            prefix='TB' if key=='A' else 'BT'
            assert all(v['success']==k.startswith(prefix) for k,v in row['routes'].items())
            assert row['pivots']==([0,(-1)**n] if key=='A' else [1,0])
            data[key]=row
            if n==4:
                demo[key]=dict(matrix=m,**row)
        for name in ['divisors','terminal','rows','cols','solution','good','total']:
            assert data['A'][name]==data['B'][name]
        counts[n]=[data['A']['good'],data['A']['total']]
    assert demo['A']['divisors']==[1,1,1,2,3,4,1,1]
    assert demo['A']['rows']==[8,7,23,22]
    assert sum(a[1]*2 for a in counts.values())==2032
    return counts,demo

def sign_checks():
    kinds=[0,0]
    for seq in product([-1,1],repeat=9):
        m=[seq[i:i+3]for i in range(0,9,3)]
        clear=all(minor(m,i,j,2)for i in range(2)for j in range(2))
        kinds[int(clear)]+=1
        if clear:
            assert det(m)==0
    assert kinds==[480,32]
    j=[[1-2*(i==k)for k in range(5)]for i in range(5)]
    assert det(j)==48
    orders=list(permutations(range(5)))
    failures={2:0,3:0}
    for rr,cc in product(orders,repeat=2):
        m=[[j[r][c]for c in cc]for r in rr]
        _,_,stop=condense(m,False)
        assert stop is not None
        failures[stop[0]]+=1
    assert sum(failures.values())==14400
    s=[r[:]for r in j]
    s[2]=[x+2*y for x,y in zip(j[2],j[0])]
    layers,_,stop=condense(s)
    assert stop is None and layers[-1]==[[48]]
    return dict(local_patterns=kinds,failed_orders=failures,shear_det=det(s))

def rotate():
    # Count distinct row windows in the circular index sequence.
    checks=0
    for n in range(2,31):
        for k in range(1,n):
            for t in range(n):
                starts=set(range(n+1-k))
                moved={(i+t)%n for i in starts}
                assert len(moved-starts)==min(t,n-t,k-1,n+1-k)
                checks+=1
    old,_,stop=condense(SEVEN)
    assert stop==(3,2,2) and old[2][2][2]==0
    assert all(k for r in old[1] for k in r)
    assert sum(k==0 for r in old[2] for k in r)==1
    assert det(SEVEN)==8112
    for t in [1,6]:
        assert condense(SEVEN[t:]+SEVEN[:t])[2] is not None
    new,_,stop=condense(SEVEN[2:]+SEVEN[:2])
    assert stop is None and new[-1]==[[8112]] and new[2][0][2]==0
    assert old[2][2:]==new[2][:3]
    before={tuple(r) for r in old[2]}
    assert len({tuple(r) for r in new[2]}-before)==2
    return dict(window_checks=checks,old=old[2],after=new[2],det=8112)

def main():
    if not __debug__:raise RuntimeError("Enable assertions for the replay.")
    printout=replay_print()
    counts,examples=check_pairs()
    signs=sign_checks()
    windows=rotate()
    print('Printed examples:',printout)
    print('Successful / total per twin:',counts)
    print('Sign controls:',signs)
    print('Window cases:',windows['window_checks'],'rotated determinant:',windows['det'])
    if len(sys.argv)==2:
        with Path(sys.argv[1]).open('x',encoding='utf8') as dest:
            json.dump(dict(printed=printout,counts=counts,examples=examples,signs=signs,windows=windows),dest,indent=1)
            dest.write('\n')
    elif len(sys.argv)>2:raise SystemExit('usage: python3 -B check.py [new-results.json]')
    print('All bounded checks passed.')

if __name__=='__main__':
    main()

