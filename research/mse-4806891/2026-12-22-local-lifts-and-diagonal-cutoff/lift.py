from itertools import product
from math import gcd

def norm_values(x,y):
    return x*x+y*y,(x-1)*(x-1)+y*y,x*x+(y-1)*(y-1),(x-1)*(x-1)+(y-1)*(y-1)

def survivors(p,k):
    L=[(0,0)]
    m=1
    for j in range(1,k+1):
        R=m*p
        S=bytearray(R)
        for x in range(R):S[x*x%R]=1
        nxt=[]
        letters=tuple(product(range(p),repeat=2))
        for x,y in L:
            for a,b in letters:
                u,v=x+a*m,y+b*m
                if all(S[n%R] for n in norm_values(u,v)):nxt.append((u,v))
        yield j,nxt
        L=nxt
        m=R

for p,k in [(3,3),(7,4),(11,3),(19,2),(23,2),(31,2)]:
    eps=int(any(x*x%p==2 for x in range(p)))
    base=None
    for j,L in survivors(p,k):
        if j==1: base=len(L)
        pred=(base-2*eps)*p**(2*(j-1))+2*eps*p**(2*(j//2))
        assert len(L)==pred,(p,j,len(L),pred)
        print(f"p={p} k={j}: {len(L)}; base {base}; eps {eps}; formula {pred}")
        if j==1 and p in [3,7,11]:print(f"pairs at p={p}: {L}")
    S=set(x*x%p for x in range(p))
    anis={norm_values(x,y)[0]%p for x in range(p) for y in range(p) if x or y}
    assert 0 not in anis
    assert sum((x*x+y*y)%p in S for x in range(p) for y in range(p) if x or y)==(p*p-1)//2
print("Independent lift replay passed.")
