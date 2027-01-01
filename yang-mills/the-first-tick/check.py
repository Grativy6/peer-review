"""Independent finite checks. Python 3 with assertions on. No Wilson field simulation."""
from itertools import product,combinations
from math import sin,pi,cos,sqrt,fsum
from collections import Counter
import walk

def mid(n,kmax=16):
    # Integrate over [0,pi]^3 by evenness. Combine axis permutations.
    w=[4*sin((j+.5)*pi/(2*n))**2 for j in range(n)]
    s=[0.]*(kmax+1)
    for i in range(n):
        for j in range(i+1):
            a=w[i]+w[j]
            for k in range(j+1):
                d=a+w[k]
                u=(1 if i==k else (3 if i==j or j==k else 6))*sqrt(d/(d+4))
                z=2/(d+2+sqrt(d*(d+4)))
                for h in range(kmax+1):
                    s[h]+=u
                    u*=z
    return [(4*x/(3*n**3))**2 for x in s]

def walks():
    start=(0,)*4; c=Counter({start:1})
    for n in range(11):
        assert sum(c.values())==8**n
        for k in range(n+1):
            for j in range(2):assert c[j,0,0,k]==walk.ways(n,k,j)
        b=Counter()
        for a,m in c.items():
            for r in range(4):
                for sign in (1,-1):
                    q=list(a);q[r]+=sign
                    b[tuple(q)]+=m
        c=b

def matrix(n):
    points=list(product(range(n),repeat=4))
    edges=list(product(points,range(4)))
    def shift(x,j):return x[:j]+((x[j]+1)%n,)+x[j+1:]
    def curl(wrap):
        rows=[]
        for x in points:
            for i,j in combinations(range(4),2):
                if wrap or max(x[i],x[j])<n-1:
                    rows.append(((x,i,j),{(x,i):1,(shift(x,i),j):1,(shift(x,j),i):-1,(x,j):-1}))
        return rows
    def dot(x,y):return fsum(a*b for a,b in zip(x,y))
    def orth(rows):
        basis=[]
        for e in edges:
            x=[r.get(e,0) for _,r in rows]
            for v in basis:
                b=dot(x,v)
                if b:x=[a-b*c for a,c in zip(x,v)]
            u=sqrt(dot(x,x))
            if u>1e-8:basis.append([z/u for z in x])
        return list(zip(*basis))
    op=curl(False);per=curl(True)
    L=orth(op);F=orth(per)
    idp={r:i for i,(r,_) in enumerate(per)}
    ids=[idp[r] for r,_ in op];diag=[dot(a,a)-dot(F[j],F[j]) for a,j in zip(L,ids)]
    assert min(diag)>-1e-8 and sum(diag)<=len(per)-len(op)+1e-7
    for i,x in enumerate(L):
        for j,y in enumerate(L):
            if j>i:break
            assert abs(dot(x,y)-dot(F[ids[i]],F[ids[j]]))<=(diag[i]+diag[j])/2+1e-7
    v=[4*sin(pi*j/n)**2 for j in range(n)]
    for k in range(n):
        g=0
        for x in points:
            t=sum(v[j] for j in x)
            if t:g+=(v[x[0]]+v[x[1]])*cos(2*pi*k*x[3]/n)/t
        px=idp[((0,0,0,k),0,1)]
        assert abs(g/n**4-dot(F[px],F[0]))<1e-8
    print('PASS projections and Fourier coefficient, side',n,'ranks',len(L[0]),len(F[0]))

if __name__=='__main__':
    walks();print('PASS direct 4D walk counts to 10 steps')
    for n in (2,3):matrix(n)
    a=mid(64);b=mid(128)
    for k in (0,1,2,3,4,8,16):
        lo,hi=walk.enclose(512,k)
        print('lag',k,'midpoints at 64 and 128:',a[k],b[k])
        assert float(lo)-1e-9<=b[k]<=float(hi)+1e-9
        assert abs(a[k]-b[k])<2e-7
    print('PASS 3D midpoint comparison to 512-step enclosures to numerical tolerance.')
