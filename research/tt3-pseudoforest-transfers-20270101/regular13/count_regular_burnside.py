"""Independent exact count of non-isomorphic regular tournaments.

Odd cycle type only. Between permutation cycles of lengths a,b are
gcd(a,b) pair orbits, each contributing b/g or a/g wins at each vertex.
Cycles of size 1 use score-multiset dynamic programming, without a
catalogue or a graph-isomorphism program.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, factorial, gcd, prod

def key(states):return tuple(sorted(states))

@lru_cache(None)
def degrees(S):
    n=len(S)
    if not n:return 1
    if S[0]<0 or S[-1]>=n or sum(S)!=comb(n,2):return 0
    q=0
    for j,x in enumerate(S,1):
        q+=x
        if q<comb(j,2):return 0
    if n==1:return 1
    if S[0]==0:return degrees(tuple(x-1 for x in S[1:]))
    if S[-1]==n-1:return degrees(S[:-1])
    pivot=S[0]
    U=group_update(S[1:],pivot,1)
    return sum(w*degrees(T) for T,w in U)

@lru_cache(None)
def group_update(S,t,drop):
    """Choose t vertices that keep their score; all others lose drop."""
    if not 0<=t<=len(S):return ()
    groups=tuple(sorted(Counter(S).items()))
    out=Counter()
    tails=[sum(c for _,c in groups[i:]) for i in range(len(groups)+1)]
    def rec(i,k,arr,w):
        if i==len(groups):
            assert k==0
            out[key(arr)]+=w
            return
        d,c=groups[i]
        for x in range(max(0,k-tails[i+1],c if d<drop else 0),min(c,k)+1):
            rec(i+1,k-x,arr+(d,)*x+(d-drop,)*(c-x),w*comb(c,x))
    rec(0,t,(),1)
    return tuple(out.items())

def odd_parts(n,top=None):
    if not n:
        yield ();return
    if top is None:top=n
    for j in range(min(n,top),0,-1):
        if j%2==0:continue
        for r in odd_parts(n-j,j): yield (j,)+r

def fixed(T):
    n=sum(T);d=(n-1)//2
    m=T.count(1); H=tuple(x for x in T if x>1)
    sy=prod(2**((a-1)//2) for a in H)
    pairs=[(i,j) for i in range(len(H)) for j in range(i+1,len(H))]
    @lru_cache(None)
    def remaining(k,req,S):
        if k==len(H):return degrees(S)
        return sum(c*remaining(k+1,req,P) for P,c in group_update(S,req[k],H[k]))
    @lru_cache(None)
    def route(j,req):
        if min(req,default=0)<0:return 0
        if j==len(pairs):return remaining(0,req,(d,)*m)
        u,v=pairs[j];a,b=H[u],H[v];g=gcd(a,b)
        ans=0
        for w in range(g+1):
            q=list(req)
            q[u]-=w*(b//g);q[v]-=(g-w)*(a//g)
            ans+=comb(g,w)*route(j+1,tuple(q))
        return ans
    return sy*route(0,tuple(d-(a-1)//2 for a in H))

expected={1:1,3:1,5:1,7:3,9:15,11:1223,13:1495297}
for n,val in expected.items():
    fac=factorial(n); terms=0; labeled=0;parts=0
    for T in odd_parts(n):
        F=fixed(T)
        if T==(1,)*n:labeled=F
        cent=prod(a**m*factorial(m) for a,m in Counter(T).items())
        assert fac%cent==0
        terms+=(fac//cent)*F;parts+=1
        if n==13:print('cycle-type',T,'fix',F,'class',fac//cent,flush=True)
    assert terms%fac==0
    q=terms//fac
    print('n',n,'labeled',labeled,'odd-types',parts,'unlabeled',q,flush=True)
    assert q==val
print('EXIT0 Burnside quotient and catalogue count agree')
