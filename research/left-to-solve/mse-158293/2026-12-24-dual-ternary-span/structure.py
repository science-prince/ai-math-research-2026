from collections import defaultdict
from fractions import Fraction
from math import log
import json,sys
C=(1,2,3,5)
def F(v): return (3*v + (v%4==1))//2
def B(v): return (2*v + (v%3==1))//3
def it(v,m):
 for _ in range(m): v=F(v)
 return v
def offset(v): return 2-v%4 if v%2 else 0
def phase(v): return 1 if v%4 in (1,2) else -1
def twoex(v):
 c=(v & -v).bit_length()-1
 return c
def raw(v): return 5*v+(3 if v%2 else 2)
def tail(v):
 t=0
 while F(v+1) == F(v)+1:
  v=F(v); t+=1
 return t,v
L=int(sys.argv[1]) if len(sys.argv)>1 else 16
states={(0,0,0)}
stats=[]
for m in range(1,L+1):
 M=3**m
 inv=(M+1)//2
 states={((3*z+e)*inv%M, e if m==1 else a, e)
         for z,a,b in states for e in (-1,0,1) if e==0 or b==0}
 assert len({a for a,_,_ in states})==len(states)
 A=(4*2**m-(-1)**m)//3
 assert len(states)==A
 actual=defaultdict(lambda:[0,0])
 inv_checks=0
 for r in range(2**(m+1)):
  y=it(r,m)
  assert 0<=y<2*M
  z=y
  for _ in range(m):
   assert z%2==0 or z%3==0
   zz=B(z)
   assert F(zz)==z
   z=zz
   inv_checks+=1
  assert z==r
  freq=actual[y%M]
  freq[0]+=1
  freq[1]+=1 if r%2 else 2
 pred={z: [2 if b==0 else 1, (2 if b==0 else 1)*(2 if a==0 else 1)]
       for z,a,b in states}
 assert dict(actual)==pred
 numer=sum(s[1]**2 for s in actual.values())
 s2=Fraction(numer,(3*2**m)**2)
 assert s2==Fraction(25,27*2**m)-Fraction(4*(-1)**m,27*4**m)
 stats.append((m,A,inv_checks,str(s2*A)))
h=0
for x in range(1,65537):
 t,y=tail(x)
 assert t==twoex(raw(x))-1 and y%4 in (0,3)
 assert it(x+1,t)==y+1
 assert (phase(x)==1 and phase(F(x))==-1)==(x%8 in (2,5))
 h=max(h,t)
for k in range(1,13):
 P=2**(k+2)
 reps=[r for r in range(P) if twoex(raw(r))-1==k]
 assert len(reps)==2 and {it(r,k)%4 for r in reps}=={0,3}
 for j in range(2,9):
  # For exactly k rounds at each of 2*(2^(j-2)) smaller lifts the exit map is a bijection.
  mod=2**j
  got=[it(r+(P*w),k)%mod for r in reps for w in range(2**(j-2))]
  assert sorted(got)==[x for x in range(mod) if x%4 in (0,3)]
print(json.dumps(dict(levels=stats,good_span_checks=65536,max_span=h,escape_lifts=12*sum(2*(2**(j-2)) for j in range(2,9)))))
