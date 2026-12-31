
from __future__ import annotations
import json,random,time,hashlib

a={-2:0,-1:0,0:0,1:1}
for i in range(2,37):a[i]=(a[i-1]^i)-a[i-2]
for i in range(-3,-14,-1):a[i]=(a[i+1]^(i+2))-a[i+2]
def w(j,x,y,n):
 assert j in [-12,36]
 if j>=2:
  for i in range(2,j+1):
   q=a[i-1]//128
   x,y=y,((y+q)^n)-q-x
  return y
 for z in range(-1,j-1,-1):
  i=z+2;q=a[i-1]//128;tau=i//128
  x,y=((x+q)^(n+tau))-(q^tau)-y,x
 return x
def root(j,n,y):
 x=0
 for _ in range(2+max(abs(n).bit_length(),abs(n-1).bit_length())):
  x-=w(j,x,y,n)
 assert w(j,x,y,n)==0
 return x
def mk(n,y):
 L=n+1
 Y=y%L
 return 4+4*L*((Y==L-5)-(Y in [L-3,L-1]))
start=time.monotonic()
basic=0
# General affine iff, checked for every residue and both slopes through s=7.
for s in range(1,8):
 L=1<<s
 for n in range(-L,L):
  for e in (-1,1):
   actual=all(((z^n)-(e*z+n))%L==0 for z in range(L))
   expected=n%(L//2)==(0 if e==1 else L//2-1)
   assert actual==expected,(s,n,e)
   basic+=1
mers=0
for z in range(3,13):
 n=(1<<z)-1
 for y in range(n+1):
  assert root(36,n,y)==mk(n,y)
  mers+=1
R=random.Random(73541);run=0;dig=hashlib.sha256()
for i in range(12288):
 j=(36,-12)[i&1]
 r=R.randrange(0 if j==36 else 1,11);s=R.randrange(1,18)
 L=1<<r;mod=1<<s
 tail=R.randrange(L) if j==36 else R.randrange(L//2)*2+1
 flavor=R.randrange(2)*((mod//2)-1)
 n0=R.randrange(-128,129)*mod//2+flavor
 n1=n0+R.randrange(-122,129)*mod//2
 n=(n0*L)+tail;nprime=(n1*L)+tail
 x=R.randrange(-(1<<30),1<<30); y=R.randrange(-(1<<30),1<<30)
 xp=x+R.randrange(-86,91)*L;yp=y+R.randrange(-86,91)*L
 v=w(j,x,y,n);vprime=w(j,xp,yp,nprime)
 assert (vprime-v-(xp-x))%(L*mod)==0,(j,r,s,n,nprime,x,y)
 q=root(j,n,y);qp=root(j,nprime,yp)
 assert (q-qp)%(L*mod)==0,(j,r,s,n,nprime,q,qp)
 dig.update((json.dumps([j,r,s,n,nprime,x,y,xp,yp,v,vprime,q,qp],separators=(',',':'))+'\n').encode())
 run+=1
# Canonical examples with huge signed modulus cannot be simulated by float arithmetic.
for t in [30,63,128,227]:
 L=1<<t
 for y in [0,1,L//2,-1,-2,-3,-4,-5,-6,-7,4*L+5,-6*L-3]:
  assert root(36,L-1,y)==mk(L-1,y)
  mers+=1
print('RUN_LIFT_AUDIT',basic,run,'MERSENNE',mers,'trace',dig.hexdigest(),'seconds',time.monotonic()-start)
