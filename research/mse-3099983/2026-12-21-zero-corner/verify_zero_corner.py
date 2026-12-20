from collections import Counter
from itertools import combinations,product
from math import isqrt
def ap4(S):
 return any(y+d in S and y+2*d in S for x,y in combinations(sorted(S),2) for d in [y-x])
def rectangle(A):
 _,d,e,t=A
 return (d,e) if d+e==t else None
sides=[(0,)+x for x in combinations(range(1,15),3)]
hist=Counter()
for A,B in product(sides,repeat=2):
 C={a+b for a,b in product(A,B)}
 if ap4(C): continue
 hist[len(C)]+=1
 assert len(C)>=9
 assert (len(C)==9)==(rectangle(A) is not None and rectangle(A)==rectangle(B))
assert dict(hist)=={9:29,10:48,12:278,13:30}
A={x*x for x in (0,960,1785,6630)}
B={x*x for x in (0,952,1800,3536)}
C={a+b for a,b in product(A,B)}
assert all(isqrt(x)**2==x for x in C)
P,Q=A-{0},B-{0}
blocks=[{0},P,Q,{a+b for a,b in product(P,Q)}]
assert all(not (x&y) for x,y in combinations(blocks,2))
assert set().union(*blocks)==C and [len(b) for b in blocks]==[1,3,3,9]
print(len(sides)**2,'ranged pairs; AP4-free histogram',dict(sorted(hist.items())))
print('Known 4x4 square data: disjoint support sizes 1,3,3,9, total 16.')
