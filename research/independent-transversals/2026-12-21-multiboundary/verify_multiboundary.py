from itertools import product
from fractions import Fraction as R
from math import comb, prod

phi=lambda s:(2-s/2)*(1-s/2)
n_checked=0
for k in (2,3,4):
 h=R(24,25*k); K=1/(2*(k-1)*h); q=K*h*h; m=comb(k,2)
 lam=phi(k*h)/(1-q)**m
 assert lam>=R(391742,390625)>1
 for a in product((h*i/6 for i in range(7)),repeat=k):
  assert phi(sum(a))>=lam*prod(1-K*a[i]*a[j] for i in range(k) for j in range(i))
  n_checked+=1
assert n_checked==2793
# d=25, 50 vertices per part. Every pair uses consecutive cyclic offsets
# of size given below (and reverse offsets in the opposite direction).
d=25; L=2*d; full=(1<<L)-1
arm=[[0]*6 for _ in range(6)]
for i,j in [(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]:
 arm[i][j]=arm[j][i]=7 if (i,j) in [(0,1),(2,3)] else 6
for i in range(4):
 for j in (4,5): arm[i][j]=arm[j][i]=3
arm[4][5]=arm[5][4]=13
assert all(sum(a)==d for a in arm)
mask=[[[0]*L for _ in range(6)] for _ in range(6)]
for i in range(6):
 for j in range(i+1,6):
  for x in range(L):
   for z in range(arm[i][j]):
    y=(x+z)%L
    mask[i][j][x]|=1<<y; mask[j][i][y]|=1<<x
for i in range(6):
 for x in range(L):
  assert sum(mask[i][j][x].bit_count() for j in range(6))==d
N=core=0
# Diagonal translation is a bijection on valid transversals;
# divide each count by L by fixing the first core vertex at 0.
for x,y,z in product(range(L),repeat=3):
 T=(0,x,y,z)
 if any((mask[i][j][T[i]]>>T[j])&1 for i in range(4) for j in range(i+1,4)): continue
 core+=1
 free4=free5=full
 for i,w in enumerate(T):
  free4&=~mask[i][4][w]; free5&=~mask[i][5][w]
 count=0; left=free4
 while left:
  lo=left&-left
  count+=(free5&~mask[4][5][lo.bit_length()-1]).bit_count()
  left-=lo
 assert count>=494
 N+=count
core*=L;N*=L
l=phi(R(24,25))/R(24,25)**6
assert l==R(192968750,191102976)
assert N>=494*core>=2*l*d**6
print('exact scalar tests',n_checked,'core transversals',core,'full transversals',N)
