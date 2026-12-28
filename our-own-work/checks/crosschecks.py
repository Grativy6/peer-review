"""Finite independent checks kept separate from all original packages."""
import itertools as it
import json,sys,math
from pathlib import Path
from fractions import Fraction as F
def words(n,k):return it.product(range(k),repeat=n)
def possible(a,b):
 mapping={}
 for x,y in zip(a,b):
  if x in mapping and mapping[x]!=y:return False
  mapping[x]=y
 return True
def interface():
 n=4;cases=0;pairs=0
 def conflict(trace,q):
  return {(i,j) for i,j in it.product(range(n),repeat=2) if trace[i]==trace[j]and q[i]!=q[j]}
 for t in words(n,2):
  for q in words(n,3):
   cases+=1
   C=conflict(t,q);assert (not C)==possible(t,q)
   need=max(len({b for a,b in zip(t,q)if a==v})for v in set(t))
   for f in words(2,2):
    assert C<=conflict(tuple(f[a]for a in t),q)
   for g in words(3,2):
    assert conflict(t,tuple(g[b]for b in q))<=C
   # Enumerate every ternary label assignment, including lower-cardinality ones.
   seen=set()
   for h in words(n,3):
    pairs+=1
    R=conflict(tuple(zip(t,h)),q)
    assert R=={(i,j)for i,j in C if h[i]==h[j]}
    if not R:seen.add(len(set(h)))
   assert min(seen)==need
 # Empty-domain totalization and reachable-image edge.
 assert len(list(words(1,0)))==0 and len(list(words(0,0)))==1
 return cases,pairs
def charter():
 z=0;strict=0;ties=0
 for a,b in it.product(range(-64,65),repeat=2):
  N=a*a+a*b+b*b
  if not N:continue
  z+=1;A=[b*(2*a+b),a*a-b*b,-a*(a+2*b)]
  M=max(x*x for x in A);P=a*b*(a-b)*(a+b)*(a+2*b)*(2*a+b)
  assert sum(x*x for x in A)==2*N*N
  assert math.prod(N*N-x*x for x in A)==-P*P
  assert M>=N*N and (sum(x*x==M for x in A)>1)==(P==0)==(M==N*N)
  if P==0:ties+=1
  else:strict+=1
  u,v=a,b
  for k in range(3):
   X=2*u+v;Y=v;assert X*Y==A[k];assert X*X+3*Y*Y==4*N
   if A[k]**2==M:
    area2=F(3*X*X*Y*Y,4*N*N)
    k2=F(max(X*X,3*Y*Y),min(X*X,3*Y*Y))
    assert F(3,4)<=area2<=1 and 1<=k2<=3
    assert area2==4*k2/(1+k2)**2
   u,v=-v,u+v
 lastA=1;lastK=1
 for m in range(1,1001):
  n=3*m*m+3*m+1;u=m+1;v=m
  assert u*u+u*v+v*v==n and u*(u+2*v)==n+m
  assert (3*(u+v)**2+1)==4*n
  area=F(3*(n+m)**2,4*n*n);k2=F((3*m+1)**2,3*(m+1)**2)
  assert F(3,4)<area<lastA and lastK<k2<3
  lastA,lastK=area,k2
 return {'nonzero':z,'ties':ties,'unique':strict,'adjacent':1000}
def finite_events():
 # Bound exp(14) by exact Taylor sums and a decreasing geometric tail.
 x=F(1);value=x
 for k in range(1,96):
  x*=F(14,k);value+=x
 tail=x*F(14,96)/(1-F(14,97))
 hi=int(value);assert hi==int(value+tail)
 mark=bytearray(b'\1')*(hi+1);mark[0]=mark[1]=0
 for d in range(2,math.isqrt(hi)+1):
  if mark[d]:mark[d*d::d]=bytes((hi-d*d)//d+1)
 powers=set()
 for p,ok in enumerate(mark):
  if ok:
   i=p
   while i<=hi:powers.add(i);i*=p
 assert 3089 in powers and 3109 in powers and all(z not in powers for z in range(3090,3109))
 assert len(powers)==93371 and (len(powers)+1023)//1024==92
 return {'exp14_floor':hi,'events':len(powers),'gap':[3089,3109],'blocks':92}
def guard():
 # Earlier residual rule for subset deletions. Exact count of missed partial losses.
 for n in range(1,13):
  assert sum(int(0<sum(x)<n) for x in words(n,2))==2**n-2
 # Equal report counts give different root counts in a two-event provenance model.
 assert len({len(set(sources))for sources in [('A','A'),('A','B')]})==2
 return [1,12]
def tri():
 # Check the equality case of the finite comparison recurrence.
 from fractions import Fraction as R
 for x in range(1,5):
  for y in range(1,5):
   q=R(x,5);c=R(y,3);prior=c
   for k in range(1,15):
    prior=q*prior+R(k,10)
    assert prior==q**k*c+sum(q**(k-j)*R(j,10)for j in range(1,k+1))
 return 224
result=dict(interfaces=interface(),charter=charter(),registry=finite_events(),deletions=guard(),rhythm=tri())
Path(sys.argv[1]).write_text(json.dumps(result,indent=1));print(result)
