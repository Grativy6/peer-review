"""Check the half-turn cancellation independently using normalized oscillator
wave functions integrated on a position grid, with no vacuum term in the packet.
For this one-mode check the displacement and probe share a quadrature."""
from math import exp,sqrt,pi,cos
dx=1/128
for N in [.25,.5,1.,2.,4.]:
 a=sqrt(N)
 b=pi/(2*a)
 # sum normalized oscillator functions of levels 1..48
 total=overlap=read=shift=norm=0.
 for i in range(-12*128,12*128+1):
  x=i*dx; v=pi**(-.25)*exp(-x*x/2)
  c=exp(-N/2);prev=0.;fn=v;packet=0.
  for j in range(1,49):
   prev,fn=fn,(sqrt(2)*x*fn-sqrt(j-1)*prev)/sqrt(j)
   c*=a/sqrt(j)
   packet+=c*fn
  packet/=sqrt(1-exp(-N))
  full=sqrt(1-exp(-N))*packet+exp(-N/2)*v
  probe=cos(sqrt(2)*b*x)
  total+=v*v*probe*dx
  read+=packet*packet*probe*dx
  shift+=full*full*probe*dx
  norm+=packet*packet*dx
  overlap+=packet*v*dx
 w=exp(-b*b/2)
 err=max(abs(total-w),abs(read+w),abs(shift+w),abs(norm-1),abs(overlap))
 assert err<5e-12,err
 print('N',N,'vacuum',total,'full',shift,'stripped',read,'error',err)
print('PASS truncated 48-level excited packets, grid check only.')
