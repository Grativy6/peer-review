"""A fixed-length family of simple winding rings. Exact geometry and arithmetic.
Only the half traces of closed paths enter the decoder. Uses Python 3.11+."""
from itertools import product
from fractions import Fraction as F
from random import Random

# Binary tetrahedral subgroup of SU(2), written in twice-unit coordinates.
one=(2,0,0,0)
group=list(product((-1,1),repeat=4))+[tuple(s if j==i else 0 for j in range(4)) for i in range(4) for s in (-2,2)]
def mul(q,u):
    a,b,c,d=q; w,x,y,z=u
    return tuple(j//2 for j in (a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w))
def inv(q):return (q[0],-q[1],-q[2],-q[3])
def mm(A,B):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]
I=[[int(i==j) for i in range(4)] for j in range(4)]
def inverse(A):
    Q=[[F(x) for x in row+idrow] for row,idrow in zip(A,I)]
    for j in range(4):
        k=next((k for k in range(j,4) if Q[k][j]),None)
        if k is None:return None
        Q[j],Q[k]=Q[k],Q[j]
        Q[j]=[a/Q[j][j] for a in Q[j]]
        for r in range(4):
            if r!=j:Q[r]=[a-Q[r][j]*b for a,b in zip(Q[r],Q[j])]
    return [r[4:] for r in Q]
def join(*paths):
    out=[paths[0][0]]
    for p in paths:
        assert p[0]==out[-1]
        out.extend(p[1:])
    return out
def straight(a,b):
    p=list(a);out=[a]
    for j in range(len(a)):
        while p[j]!=b[j]:
            p[j]+=1 if p[j]<b[j] else -1
            out.append(tuple(p))
    return out
def lines(*points):
    assert all(sum(x!=y for x,y in zip(a,b))<=1 for a,b in zip(points,points[1:]))
    return join(*(straight(a,b) for a,b in zip(points,points[1:])))

def check(s,w,seed):
    assert s>=5
    rng=Random(seed)
    L=8*s;d=4 if w else 3
    def v(x,y,z,t=0):return (x,y,z,t)[:d]
    X=v(0,0,0);Y=v(s,s,s,w);C=v(-L,0,0)
    A=[];B=[]
    for i in range(1,5):
        j=i*s//5
        A.append(lines(C,v(-L,-j,0),v(-L,-j,j-s),v(0,-j,j-s),v(0,-j,0),X))
        B.append(lines(Y,v(L,s,s,w),v(L,s,s),v(L,2*L,s),v(L,2*L+j,s),v(L,2*L+j,2*s-j),v(-L,2*L+j,2*s-j),v(-L,2*L+j,s),v(-L,2*L,s),v(-L,0,s),C))
    vertices=list(product(*[range(k+1) for k in Y]))
    edges=[(u,tuple(x+int(i==j) for j,x in enumerate(u))) for u in vertices for i in range(d) if u[i]<Y[i]]
    bases={u:join(straight(X,u),straight(u,Y)) for u in vertices}
    paths={(u,v):join(straight(X,u),[u,v],straight(v,Y)) for u,v in edges}
    unique=list({tuple(t) for t in [*bases.values(),*paths.values()]})
    length=70*s+2*w
    for p in unique:
        for a in A:
            for b in B:
                ring=join(a,p,b)
                assert len(ring)==length+1 and ring[-1]==C and len(set(ring))==length
                assert all(L-s<=max(abs(k[0]),abs(k[1]-L))<=L+s and -s<=k[2]<=2*s for k in ring)
                assert sum((int(i[1]==L and j[1]==L+1)-int(j[1]==L and i[1]==L+1)) for i,j in zip(ring,ring[1:]) if i[0]>0)==1
    # Resample only for the discrete example, until both banks have rank four.
    for trial in range(1,501):
        links={}
        def read(path):
            x=one
            for u,v in zip(path,path[1:]):
                key=(u,v) if u<v else (v,u)
                if key not in links:links[key]=rng.choice(group)
                q=links[key];x=mul(x,q if u<v else inv(q))
            return x
        D={p:[[read(join(a,p,b))[0] for b in B] for a in A] for p in unique}
        if inverse(D[unique[0]]) is not None:break
    else:raise AssertionError('rank')
    # Factor two cancels in the ratio. No link values enter this step.
    S={u:inverse(D[tuple(p)]) for u,p in bases.items()}
    data={(u,v):mm(D[tuple(p)],S[v]) for (u,v),p in paths.items()}
    assert all(mm(data[e],inverse(data[e]))==I for e in edges)
    recovered=0
    # Compare traced products on arbitrary closed words, with reversals.
    for _ in range(81):
        a,b,c=[rng.choice(vertices) for _ in range(3)]
        word=join(straight(a,b),straight(b,c),straight(c,a))
        G=I
        for i,j in zip(word,word[1:]):
            G=mm(G,data[i,j] if i<j else inverse(data[j,i]))
        assert sum(G[i][i] for i in range(4))/4==F(read(word)[0],2)
        recovered+=1
    print('PASS dim',d,'edges',len(edges),'distinct rings',len(unique)*16,'length',length,'bank draw',trial,'decoded words',recovered)
if __name__=='__main__':
    for a,b in product(group,repeat=2):assert mul(a,b) in group
    check(5,0,17);check(5,1,21)
