"""Independent standard-library replay of the finite-even Lean data choices."""
import json
import sys
from hashlib import sha256
from math import isqrt
from itertools import zip_longest

def add(a,b):
    return [x+y for x,y in zip_longest(a,b,fillvalue=0)]

def scale(a,k):
    return [k*x for x in a]

def step(p):
    b,a,c=p
    return (add(scale(b,-1),[0]+scale(c,-1)),
            add(b,add(scale(a,-1),c)),add(a,scale(c,-1)))

def rows(m):
    p=([1],[],[])
    for _ in range(m):
        p=step(p)
    return p

def verify(m,T,B,N,h,c,mix,expected_n_rows):
    R=rows(m)
    if mix:
        R=tuple(add(scale(a,m+1),b) for a,b in zip(R,step(R)))
    c=int(c)
    L=[(a,i,j) for j,P in enumerate(R) for i,a in enumerate(P) if a]
    assert L[-1]==(c,h,2)
    w=3*h+2*m
    assert all(3*i+m*j<=w for _,i,j in L[:-1])
    assert w<=3*m and 4*abs(c)<=T**(3*m-w)
    assert sum(abs(a)*T**(3*i+m*j) for a,i,j in L[:-1]) < abs(c)*T**w
    assert T**3==B
    Q=list(range(25,B,24))
    assert len(Q)==N and B<=25+24*N
    n_rows=0
    for ell in range(5,400):
        if any(ell%d==0 for d in range(2,isqrt(ell)+1)):
            continue
        image={(z**3-z)%ell for z in range(ell)}
        allowed={a for a in range(ell) if (pow(a,m,ell)-a)%ell in image}
        new=[q for q in Q if q%ell in allowed]
        if len(new)<len(Q):
            Q=new
            n_rows+=1
        if not Q:break
    assert not Q and n_rows==expected_n_rows
    return N,n_rows

with open(sys.argv[1]) as inp:
    data=json.load(inp)
assert [t[0] for t in data]==[m for m in range(14,111) if m%6 in (2,4)]
v=[verify(*row) for row in data]
assert sum(n for n,_ in v)==18297
assert sum(r for _,r in v)==444
print('33 complete exponents; 18297 low-grid cases; 444 accepted modulus-mask rows')
print('normalized manifest SHA',sha256(json.dumps(data,separators=(',',':')).encode()).hexdigest())
