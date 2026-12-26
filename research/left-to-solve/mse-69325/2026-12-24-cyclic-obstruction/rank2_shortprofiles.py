from itertools import combinations_with_replacement,combinations,permutations
from collections import Counter
allperms=list(permutations(range(4)))
pairs=tuple(combinations(range(4),2))
def mapt(p,T):
    return tuple(sorted(sum(((i>>j)&1)<<p[j] for j in range(4)) for i in T))
N=Counter()
for T in combinations_with_replacement(range(16),8):
    nums=tuple(a.bit_count() for a in T)
    if sum(nums)!=12 or sum(n*(n-1)//2 for n in nums)!=6:continue
    if any(sum(t>>i&1 for t in T)!=3 for i in range(4)):continue
    if any(sum((t>>i&1) and (t>>j&1) for t in T)!=1 for i,j in pairs):continue
    if any(mapt(p,T)<T for p in allperms):continue
    print(T,nums)
    N[tuple(sorted(nums))]+=1
print(N)
