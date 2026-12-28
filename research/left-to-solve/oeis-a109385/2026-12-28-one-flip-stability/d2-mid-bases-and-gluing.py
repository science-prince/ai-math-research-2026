# Adapted from the exact-two-cofactor-optimum verifier of Wider R68 in personal PR #278.
# Only the shift, loop range and report wording change here.
from functools import lru_cache
from itertools import permutations, product
from math import comb
FACES=((0,),(1,),(2,),(3,),(0,1),(0,2),(1,3),(2,3),(0,1,2,3))
SUPERS=tuple(tuple(j for j,g in enumerate(FACES) if len(g)==2*len(f) and set(f)<set(g)) for f in FACES)
SHIFT=(0,1,1,2)
MASKS=(1,3,6,13,29,59)
TIES=([1],[2,3],[6],[13],[29],[58,59])
def runs(x):
    out=[]; b=0
    while x>>b:
        if (x>>b)&1:
            a=b
            while (x>>(b+1))&1: b+=1
            out.append(((1<<(b+1))-(1<<a),b,comb(b,a)))
        b+=1
    return out
def profile(B,rows,R):
    a,b,c,d=rows
    masks=(a,b,c,d,a&b,a&c,b&d,c&d,a&b&c&d)
    s=[0]*(B+1)
    for i,x in enumerate(masks):
        for run,end,w in R[x]:
            if all(masks[j]&run!=run for j in SUPERS[i]): s[end]+=w
    return tuple(s)
def verify_bases():
    total=0
    for B in range(6):
        R=list(map(runs,range(1<<(B+1))))
        size=tuple(max(B+1-w,0) for w in SHIFT)
        opts=tuple(range(1<<d) for d in size)
        sym={tuple((p>>w)&(r.stop-1) for w,r in zip(SHIFT,opts)):p for p in range(1<<(B+1))}
        def coeff(v):
            return tuple(sum(v[b]*comb(29,b-j) for b in range(j,B+1)) for j in range(B+1))
        winner=next(rows for rows,p in sym.items() if p==MASKS[B])
        best=coeff(profile(B,winner,R))
        seen={}; ties=[]
        for rows in product(*opts):
            sig=profile(B,rows,R)
            if sig not in seen: seen[sig]=coeff(sig)
            z=seen[sig]
            assert all(x<=y for x,y in zip(z,best)),(B,rows,z,best)
            if z[0]==best[0]:
                assert rows in sym,(B,rows)
                ties.append(sym[rows])
        assert sorted(ties)==TIES[B],(B,ties)
        configs=1<<sum(size); total+=configs
        print('base',B,configs,len(seen),best,sorted(ties),flush=True)
    assert total==1118482
def W(n,a,b):
    return comb(n,b)*comb(b,a)
def comparison(m):
    n=m+2
    @lru_cache(None)
    def S(B):
        if B<0: return 0
        return max([S(B-1)]+[W(n,a,B)+S(a-2) for a in range(B+1)])
    @lru_cache(None)
    def P(B):
        if B<0: return 0
        assert 3*B+1<=m
        if B<=5: return sum(comb(n,b)*v for _,b,v in runs(MASKS[B]))
        return max(W(n,c,B)+P(c-2) for c in {B//2,(B+1)//2})
    cutoff=(m-1)//3
    for B in range(cutoff+1): assert P(B)==S(B),(m,B)
    k,r=divmod(n,3)
    bal=set(permutations((k,)*(3-r)+(k+1,)*r))
    score=max(W(n,A,A+d)+P(A-2)+P(z-2) for A,d,z in bal)
    assert score==S(n),m
    print('dimension',n,'checked',cutoff+1,'prefixes','score',score if n<130 else (str(score)[:8]+'...'),flush=True)
    return cutoff+1
if __name__=='__main__':
    verify_bases()
    c=sum(comparison(m) for m in range(29,120))
    print('PASS finite gap dimensions and',c,'prefix comparisons')
