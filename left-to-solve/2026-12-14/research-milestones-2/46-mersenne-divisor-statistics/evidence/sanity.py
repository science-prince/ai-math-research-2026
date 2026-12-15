"""Independent exact-integer sanity checks. Not a Lean checker or an official proof."""
from itertools import product
from math import isqrt, prod
from collections import Counter

def prime(q):
    return q>=2 and all(q%d for d in range(2,isqrt(q)+1))
def check(p,fac):
    assert prime(p) and p>=3
    assert all(prime(q) and (q-1)%p==0 and 1<=e<p-1 for q,e in fac.items())
    m=prod(q**e for q,e in fac.items())
    if (m-1)%p**2: return
    dd=[prod(q**i for q,i in zip(fac,ind)) for ind in product(*(range(e+1) for e in fac.values()))]
    assert len(dd)==len(set(dd))
    exc={q:e for q,e in fac.items() if (q-1)%p**2}
    T=len(dd)
    G=sum((d-1)%p**2==0 for d in dd)
    E=sum((d-1)**2 for d in dd)
    assert all(m%d==0 and (d-1)%p==0 for d in dd)
    assert len(exc)!=1 and T%p and G>=2
    for d in dd:
        z=m+1-d-m//d
        assert z==(d-1)*(m//d-1)
        assert ((z%p**4==0 and (d-1)%p**2==0) or
                (z%p**2==0 and z%p**3 and (d-1)%p**2))
    assert (not exc)==(G==T)
    assert bool(exc)==(2*G==T or 8*G<=3*T)
    assert bool(exc)==bool(E%p**3 or 8*G<=3*T)
    if T<=5: assert bool(exc)==bool(E%p**3)
    if max(exc.values(),default=0)>=2: assert 3*G<=T
    if len(exc)>=3: assert 8*G<=3*T
    for a,b in product(exc,repeat=2):
        if exc[a]==exc[b]==1 and (a-b)%p**2 and (a*b-1)%p**2:
            assert 4*G<=T and len(exc)>=3
    return (G,T,E)
if __name__=="__main__":
    if not __debug__: raise SystemExit("Enable assertions.")
    tally=Counter()
    for p in (3,5,7,11,13,17):
        qs=[q for q in range(p+1,p*275+1,p) if prime(q)]
        # Cover at least two choices of prime in each slope class, whenever present.
        qs=[q for q in qs if sum(r<q and (r-q)%p**2==0 for r in qs)<2][:8]
        for es in product(range(min(4,p-1)),repeat=len(qs)):
            if not 1<=sum(es)<=7: continue
            res=check(p,{q:e for q,e in zip(qs,es) if e})
            if res:
                G,T,E=res
                tally["total"]+=1
                tally["no exception" if G==T else "half" if 2*G==T else "sparse"]+=1
                if G<T and not E%p**3: tally["exception with vanishing energy"]+=1
    print("Synthetic inputs without a Mersenne constraint; exact check of the divisor-statistic identities:",dict(tally))
    G,T,E=check(5,{11:1,61:1,41:1,191:1})
    assert 8*G==3*T
    print("Synthetic equality example p=5: G=%d T=%d"%(G,T))
    for p in (1093,3511):
        assert prime(p) and pow(2,p-1,p**2)==1
        qs=[q for q in range(1+2*p,1+202*p,2*p) if pow(2,p,q)==1 and prime(q)]
        assert all((q-1)%p**2 and pow(2,p,q**2)!=1 for q in qs)
        print("Known exponents outside p>200000; p, q's, slopes:",p,qs,[(q-1)//p for q in qs])
        if p==1093:
            a,b=qs
            assert (a-b)%p**2 and (a*b-1)%p**2
