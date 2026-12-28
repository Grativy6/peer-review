"""Small independent replays for the PAL Atlas and dependent works. Standard library only."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import permutations,product,combinations
from math import isqrt,factorial
from pathlib import Path
import json,sys
out={}
def grid():
 # Exact all admissible partitions. A separate q-split need not be on that grid.
 for k in range(1,101):
  parts=[(a,k-a)for a in range(k+1)]
  assert min(abs(a-b)for a,b in parts if a!=b)==(1 if k%2 else 2)
  pos,neg=F(k+1,2),F(k-1,2)
  assert pos+neg==k and pos-neg==1 and ((pos,neg) in parts)==bool(k%2)
 out["grid"]={"range":[1,100],"units":"q","zero_total_has_unequal_split":False}
def golden():
 # D=3*epsilon/pi = 6 n beta - K = 9 n - K - 3 n sqrt(5).
 # R(n) nearest integer to 3 n sqrt(5). Compare twice the root to odd endpoints.
 # Exact integer square tests also certify the two half-open bin boundaries.
 def near(n):
  a=(1+isqrt(180*n*n))//2
  assert (2*a-1)**2 <180*n*n< (2*a+1)**2
  return a
 def code(n,m):
  a=near(n);k=9*n-a
  return k%6,m*a-near(m*n)
 examples={}
 for m in [10,100,1000,10000]:
  counts={};pair={};first={}
  for n in range(1,6*(m+1)+2):
   j,r=code(n,m)
   if r in counts and 'residual'not in first:first['residual']=[counts[r],n,r]
   if (j,r) in pair:
    first['pair']=[pair[j,r],n,j,r];break
   counts[r]=n;pair[j,r]=n
  assert len(first)==2
  examples[m]=first
 assert examples[1000]=={'residual':[2,331,-416],'pair':[3,4184,1,-125]}
 steps=Counter()
 for n in range(1,10001):
  a=near(n);k=9*n-a
  assert (k-1)%6!=k%6
  steps[9-near(n+1)+a]+=1
  # Pellet of exact information: the algebraic conjugate norm never vanishes.
  assert a*a-45*n*n!=0
 assert set(steps)=={2,3}
 fib=[0,1]
 for k in range(2,84):fib.append(fib[-1]+fib[-2])
 for k in range(4,82):assert 9*fib[k+2]-near(fib[k+2])==6*fib[k]
 out['golden']={'rounding':'nearest in units pi/(3*m)','first_repeats':examples,'step_counts':steps,'fib_k':[4,81]}
def factor(n):
 fs=Counter();k=2
 while k*k<=n:
  while n%k==0:fs[k]+=1;n//=k
  k+=1
 if n>1:fs[n]+=1
 return fs
def eisenstein():
 bound=10000;R=isqrt((4*bound)//3);count=Counter()
 for a,b in product(range(-R,R+1),repeat=2):
  n=a*a+a*b+b*b
  if not 1<=n<=bound:continue
  count[n]+=1
  u,v=a,b;points=set()
  for _ in range(6):
   points.add((u,v));u,v=-v,u+v
   assert u*u+u*v+v*v==n
  assert len(points)==6 and (u,v)==(a,b)
 signed=[0]*(bound+1)
 for d in range(1,bound+1):
  for k in range(d,bound+1,d):signed[k]+=(0,1,-1)[d%3]
 records=[];mx=0
 for n in range(1,bound+1):
  num=6
  for p,e in factor(n).items():
   if p%3==2 and e%2:num=0
   if p%3==1:num*=e+1
  assert count[n]==num==6*signed[n]
  if num>mx:records.append([n,num]);mx=num
 assert [a for a in records if a[0]<=100]==[[1,6],[7,12],[49,18],[91,24]]
 assert [n for n in range(1,101)if count[n]>12]==[49,91]
 assert [count[n]for n in (3,7,17,21,28,49,91)]==[6,12,0,12,12,18,24]
 # Quotient by 6 units, coefficient pair for a+b eta with eta^2=eta-1.
 def mul(x,y):
  a,b=x;c,d=y
  return a*c-b*d,a*d+b*c+b*d
 def orbit(p):
  u=p;os=[]
  for _ in range(6):os.append(u);u=mul(u,(0,1))
  return min(os)
 def conj(p):return p[0]+p[1],-p[1]
 def packets(words):
  C=Counter()
  for x in words:
   p=(1,0)
   for u in x:p=mul(p,u)
   C[orbit(p)]+=1
  return sorted(C.values())
 a=(2,1);b=(3,1);A=[a,conj(a)];B=[b,conj(b)]
 assert packets(product(A,A))==[1,1,2]
 assert packets(list(product(A,B))+list(product(B,A)))==[2]*4
 for gamma in [F(-1),F(0),F(1,2),F(1)]:
  assert 1-gamma**2>=0
  for u,v in product([1,1j,-1,-1j],repeat=2):
   z=(u.conjugate()*(u+float(gamma)*v)+v.conjugate()*(v+float(gamma)*u)).real
   assert z==2+2*gamma*(u.conjugate()*v).real and z>=0
 assert 1-F(3,2)**2<0
 assert [2+2*x for x in (0,1,-1)]==[2,4,0]
 out['shell']={'bound':bound,'radius_box':R,'occupied':len(count),'points':sum(count.values()),'records':records,'gamma_tests':'4 dyadic real choices x 16 phase pairs, plus non-PSD 3/2'}
def cube():
 v=list(product([0,1],repeat=3));edges=[(a,b)for a,b in combinations(v,2)if sum(x!=y for x,y in zip(a,b))==1]
 image=lambda t:(t[0]-t[2],t[1]-t[2])
 deg=Counter(image(x)for e in edges for x in e);es={tuple(sorted(map(image,e)))for e in edges}
 assert len(es)==len(edges)==12 and deg[(0,0)]==6 and sorted(deg.values())==[3]*6+[6]
 assert [t for t in v if image(t)==(0,0)]==[v[0],v[-1]]
 rim=[(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]
 assert all(tuple(sorted([a,b]))in es for a,b in zip(rim,rim[1:]+rim[:1]))
 # Cycle Laplacian. Explicit real bases for modes 0, 1, 3, 4.
 basis=[(0,[1]*6),(1,[2,1,-1,-2,-1,1]),(1,[0,1,1,0,-1,-1]),
  (3,[2,-1,-1,2,-1,-1]),(3,[0,1,-1,0,1,-1]),(4,[1,-1]*3)]
 for u,a in basis:
  assert any(a)and all(2*a[i]-a[(i+1)%6]-a[i-1]==u*a[i]for i in range(6))
 assert all(sum(u*v for u,v in zip(a,b))==0 for (_,a),(_,b)in combinations(basis,2))
 out['cube']={'edge_count':len(es),'degrees':sorted(deg.values()),'spectrum':[v for v,_ in basis]}
def walk(x,skip_diag=False):
 a=list(x);n=len(x);log=[]
 for i in range(n):
  for j in range(n):
   if i==j and skip_diag:continue
   c=int(a[i]<a[j])
   if i==j:assert not c
   if c:a[i],a[j]=a[j],a[i]
   log.append((i,j,c))
  assert a[:i+1]==sorted(a[:i+1])and a[i]==max(x)
 assert a==sorted(x)and len(log)==n*n-skip_diag*n
 for i,j,c in reversed(log):
  if c:a[i],a[j]=a[j],a[i]
 assert tuple(a)==tuple(x)
 return tuple(c for i,j,c in log)
def sweep():
 checks=[]
 for n in range(8):
  q=set()
  for x in permutations(range(n)):
   log=walk(x);q.add(log)
   assert walk(x,True)==tuple(c for i,c in enumerate(log)if i%(n+1))
  assert len(q)==factorial(n)
  for x in product(range(3),repeat=n):walk(x)
  checks.append([n,len(q),3**n])
 out['sweep']={'n_logs_triwords':checks,'collisions':['self site identity','equal-value alphabet','one chosen descending representative per orbit']}
def surfaces():
 def calc(tris):
  verts=set(v for t in tris for v in t);e=Counter(tuple(sorted(pair)) for t in tris for pair in combinations(t,2))
  assert all(n in [1,2]for n in e.values())
  boundary=[p for p,m in e.items()if m==1];d=Counter(v for p in e for v in p);bd=Counter(v for p in boundary for v in p)
  assert all(v==2 for v in bd.values())
  chi=len(verts)-len(e)+len(tris)
  assert sum(6-u for u in d.values())==6*chi+2*len(boundary)
  assert sum((4 if v in bd else 6)-u for v,u in d.items())==6*chi
  return chi,len(boundary)
 tet=list(combinations(range(4),3));disk=[(0,1,2),(0,2,3)]
 band=sum(([ (a,(a+1)%4,a+4), ((a+1)%4,(a+1)%4+4,a+4)]for a in range(4)),[])
 assert [calc(t)for t in (tet,disk,band)]==[(2,0),(1,4),(0,8)]
 out['defects']={'sphere':[2,0],'disk':[1,4],'annulus':[0,8]}
def completion():
 # S=I-vv*, v_j=sqrt(3)/2^j. Check the exact rational compressions on the rank-one direction.
 for n in range(1,31):
  v=[F(1,2**j) for j in range(1,n+1)]
  m=[[int(i==j)-3*a*b for j,b in enumerate(v)]for i,a in enumerate(v)]
  a=F(1,4**n)
  assert [sum(i*j for i,j in zip(row,v))for row in m]==[a*x for x in v]
  assert 1-3*sum(x*x for x in v)==a
  assert min(F(1,4**j)for j in range(1,n+1))==a
  if n>1:assert m[0][1]!=0
 out['completion']={'compressed_dimensions':[1,30],'first_off_diagonal':'-3/8'}
def main():
 grid();golden();eisenstein();cube();sweep();surfaces();completion()
 Path(sys.argv[1]).write_text(json.dumps(out,indent=1));print('matched',list(out))
if __name__=='__main__':main()
