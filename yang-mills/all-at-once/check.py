"""Independent rational controls. No measured continuum data."""
from fractions import Fraction as Q
from itertools import product,combinations
from random import Random
from math import prod

def verify(test):
    if not test: raise ArithmeticError("control failed")

def paint(x,i):
    a,b,c=(p%2 for p in x)
    return [(b,b^c),(a^c,1^a),(1^b,a)][i]
def shift(x,i,N):return tuple((z+(i==j))%N for j,z in enumerate(x))
def squares(N):
    for x in product(range(N),repeat=3):
        for i,j in combinations(range(3),2):
            yield ((x,i),(shift(x,i,N),j),(shift(x,j,N),i),(x,j))

def geometry():
    count=0
    for N in [2,4,6,8,10,12,16]:
        for face in squares(N):
            verify(len({paint(*p) for p in face})==4)
            count+=1
    verify(any(len({paint(*p) for p in face})<4 for face in squares(3)))
    print("PASS",count,"even torus squares and an odd seam countercontrol")

def cmul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(x):return (x[0],-x[1],-x[2],-x[3])
def rot(i,j,k):
    u,v,w=Q(i,12),Q(j,12),Q(k,12)
    z=u*u+v*v+w*w
    return tuple(a/(1+z)for a in (1-z,2*u,2*v,2*w))
def three_slices():
    rng=Random(7519)
    def sample():return rot(*(rng.randint(-5,5)for _ in range(3)))
    count=0
    for N in [2,4]:
        E=list(product(product(range(N),repeat=3),range(3)))
        faces=list(squares(N))
        for _ in range(2):
            x,L,R=({j:sample()for j in E}for _ in range(3))
            def score(y):
                temporal=sum(cmul(y[j],inv(L[j]))[0]+cmul(y[j],inv(R[j]))[0]for j in E)
                spatial=sum(cmul(cmul(y[j],y[k]),inv(cmul(y[s],y[l])))[0]
                            for j,k,l,s in faces)
                return temporal+spatial
            def move(z,j,g):return {**z,j:cmul(g,z[j])}
            home=score(x)
            for col in product(range(2),repeat=2):
                pair=[p for p in E if paint(*p)==col]
                for a in range(2):
                    j,k=rng.sample(pair,2);g,h=rot(1,1,a),rot(a,-1,1)
                    u,v=move(x,j,g),move(x,k,h)
                    eff=score(u)
                    verify(eff+score(v)==score(move(u,k,h))+home)
                    verify(2*home-eff-score(move(x,j,inv(g)))<=6*2*(1-g[0]))
                    count+=1
    print("PASS",count,"noncommuting SU(2) three-slice mixed differences and turn budgets")

def binary():
    # A finite conditional model with two separated sites and a shared neighbor.
    X=list(product([-1,1],repeat=3))
    def flip(x,i):return tuple(-z if j==i else z for j,z in enumerate(x))
    def inner(w,f,g):return sum(w[x]*f[x]*g[x]for x in X)
    count=0
    for l,r in product(X,repeat=2):
        w={x:2**(sum(x[i]==y[i]for y in [l,r] for i in range(3))+
             int(x[0]==x[1])+int(x[1]==x[2]))for x in X}
        den=sum(w.values());w={x:Q(w[x],den)for x in X}
        h={x:x[0]*x[1]-2*x[2]+x[0]*x[2]-l[0]for x in X}
        scores=[]
        for i in [0,2]:
            mask={x:x[i]*x[1]for x in X}
            g={x:mask[x]-w[flip(x,i)]*mask[flip(x,i)]/w[x]for x in X}
            verify(inner(w,g,h)==sum(w[x]*mask[x]*(h[x]-h[flip(x,i)])for x in X))
            scores.append(g)
        verify(inner(w,*scores)==0)
        verify(sum(inner(w,g,h)**2/inner(w,g,g)for g in scores)<=inner(w,h,h))
        count+=1
    print("PASS",count,"finite conditional laws with exact orthogonality and projection")
    for n in range(1,11):
        nstates=2**n
        states=list(product([-1,1],repeat=n))
        for j in range(n):
            verify(sum(x[j]*(sum(x)-sum(flip(x,j)))for x in states)==2*nstates)
            verify(sum(prod(x)*(prod(x)-prod(flip(x,j)))for x in states)==2*nstates)
        verify(sum(sum(x)**2 for x in states)==n*nstates)
        verify(sum(prod(x)**2 for x in states)==nstates)
    print("PASS 10 switch banks including the forbidden parity masks")

def area():
    rng=Random(4361)
    def dot(a,b):return sum(x*y for x,y in zip(a,b))
    def gram(a,b):return dot(a,a)*dot(b,b)-dot(a,b)**2
    for _ in range(180):
        t=[Q(rng.randint(1,10),10)for _ in range(4)]
        x,y=([rng.randint(-5,5)for _ in range(4)]for _ in range(2))
        def heat(v,n):return [x*w**n for x,w in zip(v,t)]
        k=rng.randint(1,8)
        v=[a-2*b for a,b in zip(x,y)]
        verify(dot(v,v)>0)
        a,b=heat(v,k),heat(v,k+1)
        verify(gram(heat(x,k),heat(y,k))*dot(a,a)**k<=dot(b,b)**k*gram(x,y))
    print("PASS 180 rational block comparisons")
if __name__=="__main__":
    geometry();three_slices();binary();area()
