# Independent breadth-first verifier: standard-library Python >=3.8.
from math import isqrt
from sys import argv

def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))

limits=(6,12,24,120,840,2520,5040,55440,720720,1441440,4324320,21621600,367567200,6983776800)
stages=[]
remaining={p for p in range(5,5001) if prime(p)}
previous=1
for period in limits:
    if period%previous: raise ValueError("period")
    moduli={p for p in remaining if period%(p-1)==0}
    remaining-=moduli
    stages.append((previous,period,[(l,{(i**3-i)%l for i in range(l)}) for l in sorted(moduli)]))
    previous=period
def check(q):
    good=[0]
    for old,period,tests in stages:
        good=[i+j for i in good for j in range(0,period,old)
              if (i+j)%6 in (2,4,5) and ((i+j)%2 or q%8==1)]
        for l,image in tests:
            good=[m for m in good if (pow(q,m,l)-q)%l in image]
            if not good:return True
    return False
lo,hi=map(int,argv[1:])
if not (3<=lo<hi): raise ValueError("range")
count=0
for q in range(lo,hi):
    if prime(q):
        count+=1
        if not check(q):raise ValueError(q)
print("PASS",lo,hi,"half-open; odd primes:",count)

