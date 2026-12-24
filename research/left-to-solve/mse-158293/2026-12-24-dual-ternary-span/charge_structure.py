from collections import defaultdict
from fractions import Fraction
import sys,json
def F(x): return (3*x+(x%4==1))//2
def it(x,m):
 for _ in range(m): x=F(x)
 return x
def Z(x): return (5*x+(3 if x%2 else 2))//2
def debt(x): return 1 if x%4==0 else 5 if x%4==3 else 0
states={(0,s) for s in (1,4)}
stats=[]
for m in range(1,int(sys.argv[1] if len(sys.argv)>1 else 16)+1):
 mod=3**m
 inv=(mod+1)//2
 states={(z,s) for u,s0 in states for z,s in (
   (3*u*inv%mod,5-s0),
   ((3*u-(1 if s0==1 else 5))*inv%mod,1))}
 # Zero-only prefixes may retain 2 initial states. All other words reset and are injective.
 assert len(states)==2**(m+1)
 sups={z for z,s in states}
 assert len(sups)==2**(m+1)-1
 actual=defaultdict(lambda:[0,0])
 for x in range(2**(m+1)):
  y=it(x,m)
  z=Z(y)%mod
  actual[z][0]+=1
  actual[z][1]+=1 if x%2 else 2
 assert set(actual)==sups
 assert actual[0]==[2,3]
 assert sorted(a[0] for a in actual.values())==[1]*(len(sups)-1)+[2]
 assert sorted(a[1] for a in actual.values())==[1]*(2**m-1)+[2]*(2**m-1)+[3]
 S=Fraction(sum(q[1]**2 for q in actual.values()),9*4**m)
 assert S==Fraction(5*2**m+4,9*4**m)
 stats.append([m,len(sups),str(len(sups)*S)])
print(json.dumps(dict(levels=stats)))
