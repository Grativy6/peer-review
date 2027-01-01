"""Explicit lattice paths. Exact rational quaternions, no sampled Wilson configurations."""
import itertools,random
from fractions import Fraction as F
from collections import Counter
rng=random.Random(20261231)
def mul(x,y):
 a,b,c,d=x;r,i,j,k=y
 return a*r-b*i-c*j-d*k,a*i+b*r+c*k-d*j,a*j-b*k+c*r+d*i,a*k+b*j-c*i+d*r
def inv(x):return (x[0],-x[1],-x[2],-x[3])
one=(1,0,0,0)
def prod(*x):
 z=one
 for q in x:z=mul(z,q)
 return z
def pick():
 v=[F(3,5),F(4,5),0,0] if rng.randrange(2) else [F(1,2)]*4
 rng.shuffle(v)
 return tuple(a*rng.choice([-1,1]) for a in v)
def step(p,j,u):
 q=list(p);q[j]+=u;return tuple(q)
def track(*ps):
 o=[]
 for a,b in zip(ps,ps[1:]):
  if a==b:continue
  k,=[i for i in range(3) if a[i]!=b[i]]
  d=1 if b[k]>a[k] else -1
  while a!=b:
   e=step(a,k,d)
   o.append(((min(a,e),k),d))
   a=e
 return o
def conflicts(g):
 for p,j in g:
  for t in range(3):
   if t==j:continue
   for sign in [-1,1]:
    q=step(p,t,sign)
    for e in [(q,j),(min(p,q),t),(step(min(p,q),j,1),t)]:assert e not in g,(p,j,e)
def check(L,M):
 grid={};marks=set()
 def W(*ps):
  moves=track(*ps)
  assert len(set(e for e,d in moves))==len(moves)
  for e,d in moves:
   if e not in grid:grid[e]=pick()
  return prod(*(grid[e] if d==1 else inv(grid[e]) for e,d in moves))
 o=(0,0,0);a=(1,0,0);b=(0,1,0);c=(1,1,0)
 target=W(o,a,c,b,o)
 k=(L-2)//2
 for h in range(2,2*M+1,2):
  I=(-L,-L,h);J=(0,-L,h);K=(1,-L,h);O=(0,0,h);A=(1,0,h);B=(0,1,h);E=(-L,0,h);D=(-L,1,h)
  # Raw paths, constructed separately from the factorization.
  U00=W(I,J,O,E,I)
  U10=W(I,K,A,a,o,O,E,I)
  U01=W(I,J,O,o,b,B,D,I)
  U11=W(I,K,A,a,c,b,B,D,I)
  x,y,z=U01,U11,mul(inv(U01),U00)
  H=prod(inv(y),U10,inv(z))
  assert H[0]==target[0] and prod(U11,inv(U01),U00,inv(U10))[0]==target[0]
  X=W(I,J,O,o,b,B,D,I);Y=W(I,K,A,a,c,b,B,D,I)
  # Z is a product of two return routes with a shared stem at I.
  Z=prod(W(I,D,B,b),W(b,o,O,E,I))
  assert X==x and Y==y and Z==z
  for r in range(k):
   marks.update([((0,-2-2*r,h),1),((1,-3-2*r,h),1),((-2-2*r,0,h),0)])
 assert len(marks)==3*k*M and marks<=grid.keys()
 conflicts(marks)
for L in range(6,25):
 for M in (1,2,5):check(L,M)
print('PASS 57 exact tower geometries, 152 fenced sets of four routes, corner equality and conflict check')
basis=[tuple(int(j==i) for j in range(4)) for i in range(4)]
group=basis+[tuple(-x for x in b) for b in basis]
for h in group:
 rows=[(x,y,mul(x,z),prod(y,h,z)) for x,y,z in itertools.product(group,repeat=3)]
 assert sum(a[0]*b[0]*c[0]*d[0] for a,b,c,d in rows)*64==len(rows)*h[0]
 for i in range(4):assert len({r[:i]+r[i+1:] for r in rows})==512
print('PASS all 4096 signed basis histories. Every triple uniform and the fourfold mean equals target/64.')
for i in range(32):
 h=pick()
 t=F(i+1,32)
 laws=[[(q,(1-t)/4) for q in basis]+[(pick(),t)] for _ in range(3)]
 ans=0
 for ((x,l),(y,m),(z,n)) in itertools.product(*laws):
  ans+=x[0]*y[0]*mul(x,z)[0]*prod(y,h,z)[0]*l*m*n
 assert abs(64*ans-h[0])<=63*t
print('PASS 32 biased second-moment controls. These are finite controls, not samples of the Wilson law.')
