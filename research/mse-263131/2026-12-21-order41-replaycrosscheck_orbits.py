from verify_order41 import *
for k in (3,5,6):
    fast=set(orbits(k))
    slow={canon((0,)+t) for t in combinations(range(1,P),k-1)}
    assert fast==slow
    print(k,len(slow))
