
from itertools import groupby
from functools import lru_cache
from collections import Counter
import sys
@lru_cache(maxsize=None)
def rank(w):
 r=0
 while len(w)>1:
  w=tuple(sum(1 for _ in g) for _,g in groupby(w))
  r+=1
 return r
def compress(w): return tuple(sum(1 for _ in g) for _,g in groupby(w))
def cost(w): return 1 if len(w)==1 else 2+rank(compress(w))
def comps(n):
 if n==0: yield ()
 else:
  for y in range(1,n+1):
   for z in comps(n-y):yield z+(y,)
def trace(w,match):
 z=cost(w) if match else -1
 k=j=0
 while True:
  c=cost(w)
  if z==c:
   if len(w)==1 or w[-2]<w[-1]: return k,j
   d,b=w[-1],w[-2]
   jump=max(1,b-d)
   w=w[:-1]+(d+jump,)
   j+=jump
  else:
   k=j+1; j+=1
   w=w+(1,)
  z=c
def literal_rank(w):
 r=0
 while len(w)>1:
  v=[1]
  for i in range(1,len(w)):
   if w[i]==w[i-1]: v[-1]+=1
   else: v.append(1)
  w=v;r+=1
 return r
def raw_seed(w,z):
 return [v for i,d in enumerate(w) for v in [z if i+1==len(w) else -10-i]*d]
def raw_test(w,z):
 seed=raw_seed(w,z); seq=list(seed); last=0
 for j in range(1000):
  y=literal_rank(seq)
  lens=compress(seq)
  if seq[-1]==y and (len(lens)==1 or lens[-2]<lens[-1]):return last,j
  if seq[-1]!=y:last=j+1
  seq.append(y)
 raise AssertionError((w,z))

# Independent second simulator works on chronological raw words, then compares time and index.
# A held block can jump only to (not past) the one exceptional predecessor length.
from itertools import accumulate
checks=0
for n in range(2,12):
 for w in comps(n):
  for match in (False,True):
   assert trace(w,match)==raw_test(w,cost(w) if match else -1)
   checks+=1
print('Literal raw-word vs event-jump checks:',checks)
def compressed_plain(w,match):
 z=cost(w) if match else 0
 k=t=0
 while True:
  c=cost(w)
  if c==z and (len(w)==1 or w[-2]<w[-1]):return k,t
  t+=1
  if c==z: w=w[:-1]+(w[-1]+1,)
  else: w=w+(1,);k=t
  z=c
def separator_comps(n):
 for i in range(1 << (n-1)):
  starts=[0]+[j+1 for j in range(n-1) if i>>j&1]+[n]
  yield tuple(b-a for a,b in zip(starts,starts[1:]))
assert trace((2,),False)==(3,4) and trace((1,1),False)==(5,6)
print('n=1: onset/detection 6 / 7')
fixtures=0
U=[]
A=(5,5,7,9)+tuple(2*n+1 for n in range(6,20))
for n in range(2,20):
 a=d=l=0
 for w in separator_comps(n):
  for match in (False,True):
   k,t=trace(w,match)
   assert compressed_plain(w,match)==(k,t)
   a=max(a,k); d=max(d,t); l=max(l,t-k)
   if n>=5 and t-k==n-1: assert w==(1,n-1) and not match
   fixtures+=1
 assert a==A[n-2],(n,a)
 if n>=5: assert l==n-1,(n,l)
 if n>=6: assert d==max(2*n+2,4*n-24),(n,d)
 U.append((n,d,l))
print('Exhaustive unjumped vs event-jump states:',fixtures)
print('Finite detection / lag table:',U)
bs=list(range(2,129))+[256,1024,4096,10000]
for b in bs:
 assert trace((2,1,1,1,b,1),True)==(3*b,4*b)
 assert compressed_plain((2,1,1,1,b,1),True)==(3*b,4*b)
 assert trace((1,b),False)==(b+1,2*b+1)
 assert compressed_plain((1,b),False)==(b+1,2*b+1)
print('Parametric exact onset/detection witnesses:',2*len(bs))
# Test every unresolved-by-coarse-onset-bound shape, independent of the new detection theorem.
held=direct=0
for n in range(20,30):
 target=3*n-18
 for gap in range(1,9):
  b=n-gap
  for d in range(1,gap):
   if not d<b or 2*b-d+20<target:continue
   for pre in comps(gap-d):
    w=pre+(b,d)
    z=cost(w)
    k,t=trace(w,True)
    assert raw_test(w,z)==(k,t)
    assert k<=target
    assert t<=4*n-24
    if k==target or t==4*n-24:assert w==(2,1,1,1,n-6,1) and z==6
    held+=1
 for prelen in range(1,5):
  d=n-prelen
  if 2*d+9<target:continue
  for p in comps(prelen):
   w=p+(d,)
   k,t=trace(w,False)
   assert raw_test(w,0)==(k,t)
   assert k<target and t<4*n-24
   direct+=1
print('Boundary raw replays:',held,'matched and',direct,'nonmatching')
# Deliberately weighted larger-length blocks to hit long-work edge cases.
import random
rng=random.Random(392406)
checks=0
for n in range(20,120):
 cases=[(2,1,1,1,n-6,1),(1,n-1),(n,),(n-1,1)]
 for _ in range(48):
  k=rng.choice((2,3,5,8,n))
  edges=sorted(rng.sample(range(1,n),k-1))
  xx=[0]+edges+[n]
  cases.append(tuple(b-a for a,b in zip(xx,xx[1:])))
 for w in cases:
  for match in (False,True):
   k,t=trace(w,match)
   assert compressed_plain(w,match)==(k,t)
   assert t<=4*n-24 and t-k<=n-1,(n,w,match,k,t)
   if t==4*n-24:assert w==(2,1,1,1,n-6,1) and match and cost(w)==6
   if t-k==n-1:assert w==(1,n-1) and not match
   checks+=1
print('Larger exact sampled states:',checks)
print('All comparisons passed.')
