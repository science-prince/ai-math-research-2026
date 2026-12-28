from itertools import product,permutations
from math import comb
from fractions import Fraction
from collections import Counter
N=5
F=frozenset([0,1,2,5,6,7,9,10,11,12,13,15,17,18,19,20,21,23,24,25,27,28,30,31])
faces=list(product((-1,0,1),repeat=N))
fits=lambda p,x: all(b<0 or (x>>i)&1==b for i,b in enumerate(p))
contained={p for p in faces if all(x in F for x in range(1<<N) if fits(p,x))}
primes=[p for p in contained if not any(p[:j]+(-1,)+p[j+1:] in contained for j,b in enumerate(p) if b>=0)]
def capacity(truth):
    dp=[0]*(N+3)
    for a in range(N,-1,-1):
        dp[a]=dp[a+1]
        for b in range(a,N+1):
            if not truth[b]: break
            dp[a]=max(dp[a],comb(N,b)*comb(b,a)+dp[b+2])
    return dp[0]
values=[]
for start in range(1<<N):
    v=0
    for perm in permutations(range(N)):
        x=start
        truth=[x in F]
        for i in perm:
            x^=1<<i
            truth.append(x in F)
        v+=capacity(truth)
    values.append(v)
print('truth_set', sorted(F))
print('prime_by_dimension', sorted(Counter(p.count(-1) for p in primes).items()))
print('prime_count',len(primes))
print('orientation_sums', values)
print('max_orientation_average',Fraction(max(values),120))
print('symmetric_optimum', capacity([True]*(N+1)))
assert (len(primes),max(values),capacity([True]*(N+1)))==(28,3288,32)
