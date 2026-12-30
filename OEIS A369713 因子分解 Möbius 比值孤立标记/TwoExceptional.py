#!/usr/bin/env python3
from functools import lru_cache
import hashlib
@lru_cache(None)
def up(x):
    ans={x}
    for i in range(len(x)):
        if i and x[i]==x[i-1]:continue
        for j in range(i+1,len(x)):
            if j>i+1 and x[j]==x[j-1]:continue
            ans.update(up(tuple(sorted(x[:i]+x[i+1:j]+x[j+1:]+(x[i]*x[j],)))))
    return frozenset(ans)
@lru_cache(None)
def mu(x):return 1 if len(x)==1 else -sum(mu(y) for y in up(x) if y!=x)
FIB=[0,1]
for i in range(2,100):FIB.append(FIB[-1]+FIB[-2])
def gap(a,w,v):
    if w>v:w,v=v,w
    d=0
    while w<v:w*=a;d+=1
    return d if w==v else -1
def formula(d,s):
    if d<0:n=s+1
    elif d==0:n=FIB[(s-1)//2+3]-1 if s%2 else 2*FIB[s//2+1]-1
    else:
        r=s-d-3
        n=s+1+sum((r-2*j+1)*FIB[j+1] for j in range(r//2+1))
    return (-1)**(s+1)*n
def cases():
    C={(a,w,v,s) for a in range(2,9) for w in range(2,11) for v in range(w,11) if a!=w and a!=v for s in range(8)}
    C|={(a,a**i,a**j,s) for a in (2,3,4,6) for i in range(2,7) for j in range(i,7) for s in range(12)}
    C|={(a,w,w*a**d,s) for a,w in ((4,2),(6,2),(8,4),(12,6),(9,3)) for d in range(5) for s in range(12)}
    return sorted(C)
rows=[]
for a,w,v,s in cases():
    X=tuple(sorted((a,)*s+(w,v)));d=gap(a,w,v);m=mu(X)
    assert m==formula(d,s),(a,w,v,s,m,d)
    L=(s+2)*(s+1)//(2 if w==v else 1)
    assert abs(m)*2**(s+2)<=L*3**(s+2)
    rows.append(f"{a},{w},{v},{s},{d},{m},{len(up(X))}")
    up.cache_clear();mu.cache_clear()
print("cases=%d same=%d different=%d digest=%s"%(len(rows),sum(int(x.split(",")[4])>=0 for x in rows),sum(int(x.split(",")[4])<0 for x in rows),hashlib.sha256(("\n".join(rows)+"\n").encode()).hexdigest()),flush=True)
# Direct exponent-domain reconstruction of all partitions, with independently computed mu.
def parts(n,a=1):
    if n==0:yield ()
    else:
        for j in range(a,n+1):
            for tail in parts(n-j,j):yield (j,)+tail
rows=[]
for n in range(4,23):
    data=[(X,mu(tuple(2**i for i in X))) for X in parts(n)]
    def T(u,v):return sum(m for X,m in data if len(X)>=2 and X[-2]>=u and X[-1]>=v)
    def B(u,v):return sum(m for X,m in data if len(X)>=3 and X[-3]>=2 and X[-2]>=u and X[-1]>=v)
    def G(u,v):return B(u,v)-T(u,v)
    for u in range(2,n+1):
        for v in range(u,n-u+1):
            a,b=sorted((u+2,v));c,e=(u,v+2);j,k=(max(a,c),max(b,e))
            g=G(u,v);t=T(u,v);f=B(u,v)
            assert t-T(u,u+v)==-(n==u+v)
            assert g==G(a,b)+G(c,e)-G(j,k)+(n==u+v)
            rows.append(f"{n},{u},{v},{t},{f},{g}")
    mu.cache_clear();up.cache_clear()
print("threshold_cases=%d digest=%s"%(len(rows),hashlib.sha256(("\n".join(rows)+"\n").encode()).hexdigest()),flush=True)
