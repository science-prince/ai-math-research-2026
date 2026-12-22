#!/usr/bin/env python3
"""Independently compare the two exhaustive replays and every reported first witness."""
from hashlib import sha256
from math import isqrt
from pathlib import Path
from sys import argv

base = Path(__file__).resolve().parent
a,b = (map(Path,argv[1:]) if len(argv)==3 else [base/'BITSET.log',base/'DIRECT.log'])
left=a.read_bytes(); assert left==b.read_bytes()
rows=left.decode().splitlines()
_, A, _, E = rows[0].split()
B, eligible = int(A), int(E)

# Small independent prime list by trial division, not either marking code.
ps=[2]
for u in range(3,isqrt(B)+1,2):
    if all(u%d for d in ps if d*d<=u): ps.append(u)

def prime(n):
    if n<2: return False
    for p in ps:
        if p*p>n: break
        if n%p==0: return False
    return True

def qleast(n):
    return next((q for q in ps if q*q+2<=n and prime(n-q*q)),None)

def admissible(n):
    return n>0 and n%2==0 and n%3!=1 and isqrt(n)**2!=n

K=B//2
assert eligible == K - (K+1)//3 - isqrt(B)//6
st = [(int(q),int(count),int(where)) for tag,q,count,where in
      (line.split() for line in rows if line.startswith('q '))]
holes = [int(line.split()[-1]) for line in rows if line.startswith('hole ')]
assert holes==[2,8,18,24,74,170,614,704,1010,1164,15054,21774,24476]
assert all(admissible(n) and qleast(n) is None for n in holes)
assert all(0<n<=B and admissible(n) and qleast(n)==q for q,_,n in st)
R=sum(c for _,c,_ in st)
assert rows[-1]==f"represented {R} holes {len(holes)}" and R+len(holes)==eligible
assert st[-1]==(2011,1,1805103624)
largest,_,center=st[-1]
R=[]; mx=0
for q,c,at in sorted(st,key=lambda t:t[-1]):
    if q>mx:
        R.append((at,q));mx=q

# Actual examples for the Dirichlet construction, not a proof of infinitude.
fixtures=[]
for q in (3,5,7,11,13,17,19,23):
    if q==3:
        M,R0=12,5
    else:
        P=1
        for p in ps:
            if p>=q: break
            P*=p
        M,R0=2*P,(P-q*q)%(2*P)
    # Stop below B; that suffices for every fixture retained here.
    p=next(z for z in range(R0,B-q*q+1,M) if prime(z))
    n=p+q*q
    assert admissible(n) and qleast(n)==q
    fixtures.append((q,p,n))
print(f"B={B} eligible={eligible} represented={eligible-len(holes)} holes={len(holes)}")
print(f"verified {len(st)} first-witness rows, {len(R)} record breakers and {len(fixtures)} progression cases")
print("maximal least square root:",largest,"n:",center,"companion prime:",center-largest*largest)
print("all record pairs (n,q):",R)
print("progression fixtures (q,p,n):",fixtures)
print("byte-identical census SHA256:",sha256(left).hexdigest())
