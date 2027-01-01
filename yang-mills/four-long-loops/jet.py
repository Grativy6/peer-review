"""Exact coefficient check for the ambient polynomial. Variables 0..15,
four quaternion blocks. Scaled integer inputs, no symbolic package needed."""
from collections import defaultdict
from itertools import product
from math import factorial,prod
from fractions import Fraction as F
def multiply(a,b):
 r,i,j,k=a
 w,x,y,z=b
 return (r*w-i*x-j*y-k*z,r*x+i*w+j*z-k*y,r*y-i*z+j*w+k*x,r*z+i*y-j*x+k*w)
def scalar(a,b,c,d):return multiply(multiply(a,b),multiply(c,d))[0]
def times(f,g):
 out=defaultdict(F)
 for k,v in f.items():
  for m,w in g.items():
   out[tuple(sorted(k+m))]+=v*w
 return {k:v for k,v in out.items() if v}
basis=[tuple(int(i==j) for i in range(4)) for j in range(4)]
def check(x):
 assert all(sum(z*z for z in a)==1 for a in x)
 P=scalar(*x);a=tuple(t for q in x for t in q)
 # coefficients of P(x+u)
 pol=defaultdict(F)
 for y in product(range(4),repeat=4):
  c=scalar(*(basis[j] for j in y))
  if not c:continue
  t={():F(c)}
  for j,i in enumerate(y):
   z=j*4+i
   t=times(t,{():a[z],(z,):F(1)})
  for k,v in t.items():pol[k]+=v
 corr={():F(1)}
 for i in range(16):
  corr[(i,)]=-a[i];corr[(i,i)]=F(-1,2)
 def weights(f):
  w=[F(0)]*7
  for key,val in f.items():w[len(key)]+=val*val*prod(factorial(key.count(j)) for j in set(key))
  return w
 raw=weights(pol)
 new=weights(times(pol,corr))
 assert raw==[P*P,4,24,64,64,0,0], raw
 assert new==[P*P,4*(1-P*P),16+32*P*P,160,624,1152,768],new
 print('P',str(P),'raw and tangential coefficient identities PASS')
for t in basis:check([basis[0]]*3+[t])
check([basis[0]]*3+[(F(3,5),F(4,5),0,0)])
check([(F(1,2),)*4, (F(3,5),0,F(4,5),0), (0,0,F(-5,13),F(12,13)),(F(4,5),0,0,F(3,5))])
