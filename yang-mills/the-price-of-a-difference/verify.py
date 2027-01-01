"""Independent enumeration on reversible chains. The inequalities use exact rational arithmetic."""
from fractions import Fraction as F
from itertools import product
import random
rng=random.Random(173)
def checks(n):
 # A symmetric flow + enough holding for positive semidefinite transfer.
 M=[[0]*n for i in range(n)]
 for i in range(n):
  for j in range(i):
   M[i][j]=M[j][i]=rng.randint(1,9)
 for i in range(n):M[i][i]=sum(M[i])+rng.randint(0,6)
 mass=list(map(sum,M));Z=sum(mass)
 P=[[F(x,mass[i]) for x in M[i]] for i in range(n)]
 mu=[F(y,Z) for y in mass]; f=list(range(n)); rng.shuffle(f)
 if n>2 and rng.randrange(2): f[-1]=f[0]
 mean=sum(a*b for a,b in zip(mu,f))
 f=[u-mean for u in f]
 V=sum(a*b*b for a,b in zip(mu,f));assert V>0
 paths=[(x,y,z,mu[x]*P[x][y]*P[y][z]) for x,y,z in product(range(n), repeat=3)]
 r1=sum(p*f[x]*f[y] for x,y,z,p in paths)/V
 r2=sum(p*f[x]*f[z] for x,y,z,p in paths)/V
 W=U=G=Q=0
 for x,y,z,p in paths:
  for i,j,k,s in paths:
   a,b,c=f[x]-f[i],f[y]-f[j],f[z]-f[k]
   if a<=0:continue
   Q+=p*s*a*a
   if b>0:G+=p*s*a*b
   if c>0:
    U+=p*s*a*c
    if b>0:W+=p*s*a*c
 assert Q==V and 0<=r1<=G/V
 assert r1**2<=(G/V)**2<=W/V<=U/V<=(1+r2)/2<=1
 return W<U
k=sum(checks(n) for n in (2,3,4) for i in range(40))
print('PASS 120 exact independent-copy three-time enumerations;',k,'strict losses at middle.')
def change(a,b):return (max(a,0)-max(b,0))**2+(max(-a,0)-max(-b,0))**2
for a,b,c,d in product(range(-4,5),repeat=4):
 s=change(a-c,b-d)+change(a-d,b-c)
 u=(a-b)**2+(c-d)**2
 assert u<=s<=2*u
print('PASS 6561 ordered local comparisons.')
for r in [F(i,100) for i in range(101)]:
 for n in range(1,17):
  hold=(1+r)/2
  alive=hold**(2*n)
  final=((1+r**n)/2)**2
  assert r**n<=alive<=final<=(1+r**n)/2
print('PASS 1616 two-state histories, including ties and endpoint-only checks.')
