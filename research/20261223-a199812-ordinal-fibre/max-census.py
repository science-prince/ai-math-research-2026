from collections import Counter
from functools import lru_cache
from math import comb
@lru_cache(None)
def prog(a,b):
    i=len(a)
    while i and a[i-1]<b:i-=1
    return a[:i]+(b,)
@lru_cache(None)
def sz(a):return 1+sum(map(sz,a))
@lru_cache(None)
def ht(a):return 1+max(map(ht,a),default=0)
@lru_cache(None)
def label(a):
    if not a:return "0"
    groups=[]
    for x in a:
        if groups and groups[-1][0]==x:
            groups[-1]=(x,1+groups[-1][1])
        else:groups.append((x,1))
    return "+".join(str(k) if x==() else "w^("+label(x)+")"+(("*"+str(k)) if k>1 else "") for x,k in groups)
c=[None,Counter({():1})]
weighted=0
towers={()}
t=()
for _ in range(15):
    t=(t,)
    towers.add(t)
for n in range(1,16):
    if n>1:
        cn=Counter()
        for i in range(1,n):
            for a,k in c[i].items():
                for b,l in c[n-i].items():
                    cn[prog(a,b)]+=k*l
        c.append(cn)
    d=c[n]
    assert sum(d.values())==comb(2*n-2,n-1)//n
    weighted+=sum(d.values())
    m=max(d.values());k=[(label(a),ht(a),sz(a)) for a,v in d.items() if v==m]
    if n>=5:
        assert m==max(v for a,v in d.items() if a in towers)
    print(n,m,len(k),k[:8],flush=True)
print('Total bracketings represented with exact integer weights:',weighted)
