"""Integer returns and rational transfer checks. No outside data or packages."""
from fractions import Fraction as F
from math import comb
from itertools import product
import sys,json
from pathlib import Path

def tick(v):
    a=[0]+v+[0]
    return [x+2*y+z for x,y,z in zip(a,a[1:],a[2:])]

def hallway(k,r):
    # Start at r. By tick 2(k+1-r) a return to any i<=r cannot have gone to k+2.
    d=k-r+1
    v=[0]*k
    v[r-1]=1
    u=v+[0]
    for t in range(1,2*d+1):
        u,v=tick(u),tick(v)
        if t<2*d:
            assert u[:r]==v[:r]
        else:
            assert u[:r-1]==v[:r-1] and u[r-1]-v[r-1]==1
        if t==d:
            # Simultaneous forward paths have the same visible parts.
            assert u[:-1]==v and u[-1]==1
            assert sum(x*x for x in u[r:])-sum(x*x for x in v[r:])==1
    if r==1:
        # Reflection at the left wall gives the next Catalan number.
        assert u[0]==comb(2*t+2,t+1)//(t+2)
    return v[r-1],u[r-1],4**(2*d)

def dot(x,y):return sum(a*b for a,b in zip(x,y))
def mv(K,x):return [dot(row,x) for row in K]
def kernels(s):
    a,b=1+s,1-s
    for arr,k in [
        ([[6,0,a,b],[0,6,b,a],[a,b,6,0],[b,a,0,6]],8),
        ([[18,0,3*a,3*b],[0,18,3+s,3-s],[3*a,3+s,18-4*s,0],[3*b,3-s,0,18+4*s]],24),
        ([[6,0,a,b],[0,6,b,a],[a,b,4,2],[b,a,2,4]],8)]:
        K=[[F(x,k)for x in row]for row in arr]
        assert all(min(row)>=0 and sum(row)==1 for row in K)
        assert all(K[i][j]==K[j][i] for i,j in product(range(4),repeat=2))
        yield K

def stats(s):
    x=[1,-1,0,0];y=[1,1,-1,-1];z=[0,0,1,-1]
    data=[]
    for i,K in enumerate(kernels(s)):
        assert dot(z,mv(K,z))/2==(F(3,4)if i<2 else F(1,4))
        v,w=x,y
        readings=[]
        for lag in [1,2,3]:
            v,w=mv(K,v),mv(K,w)
            readings.append([dot(x,v)/2,dot(x,w)/2,dot(y,v)/4,dot(y,w)/4])
        assert readings[0]==[F(3,4),0,0,F(1,2)]
        data.append(readings)
    a,b,c=data
    assert a[:2]==c[:2]
    assert a[1][0]==F(9,16)+s*s/16
    assert b[1][0]==F(9,16)+s*s/144
    assert a[2][0]-c[2][0]==s*s/32
    return [[str(t[0]) for t in row] for row in data]

def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    first=[hallway(k,1) for k in range(1,257)]
    assert first[8]==(1767263189,1767263190,68719476736)
    rows=0; example=[]
    for k in range(1,65):
        for r in range(1,k+1):
            obs=hallway(k,r)
            if k==9:example.append(dict(r=r,t=k+1-r,first_tick=2*(k+1-r),den=obs[2]))
            rows+=1
    assert rows==2080
    cases={str(p):stats(F(p,100))for p in range(101)}
    answer=dict(first_ticks_through=256,visible_prefixes=rows,nine=first[8],table=example,
                four_state_cases=len(cases),s_09=cases['90'])
    if len(sys.argv)==2:
        with Path(sys.argv[1]).open('x',encoding='utf8')as out:
            json.dump(answer,out,indent=1);out.write('\n')
    elif len(sys.argv)!=1:raise SystemExit('python3 -B check.py [new.json]')
    print('Matched 256 one-room horizons, 2080 prefixes and 101 rational transfers.')
    print('Nine rooms:',first[8], 'Three lag traces:',cases['90'])
if __name__=='__main__':main()

