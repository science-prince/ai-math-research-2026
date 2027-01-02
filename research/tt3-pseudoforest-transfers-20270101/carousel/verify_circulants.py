"""Independent exact verification; no search from the C++ generator is used."""
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

def S_of(n,z):
    return frozenset(x if z>>(x-1)&1 else n-x for x in range(1,n//2+1))

def is_tt(n,S,t):
    return sorted(sum((u-v)%n in S for u in t if u!=v) for v in t)==[0,1,2]

def parity_kernel_dim(n,S):
    h=n//2
    basis={}
    for a,b in combinations(sorted(S),2):
        r=0
        for x in (a,b,(b-a)%n):
            r^=1<<(min(x,n-x)-1)
        while r:
            j=r.bit_length()-1
            if j in basis:r^=basis[j]
            else:basis[j]=r;break
    return h-len(basis)

def cyclic_class(t,n):
    a,b,c=sorted(t)
    return tuple(sorted((b-a,c-b,n+a-c)))

def invariant_cover(n,S,base):
    """Base distance triples and signs derived independently from 0,a,b."""
    h=n//2
    yes=tuple(mask for mask,triples in base.items() if any(is_tt(n,S,t) for t in triples))
    adjacency=[[] for _ in range(h)]
    for x in yes:
        for i in range(h):
            if x>>i&1:adjacency[i].append(x)
    @lru_cache(None)
    def rec(R):
        if not R:return True
        low=R&-R
        return any(x&R==x and rec(R^x) for x in adjacency[low.bit_length()-1])
    return rec((1<<h)-1)

def paley_proof():
    n=7;V=range(n);S={1,2,4};E=set(combinations(V,2))
    C={t:set(combinations(t,2)) for t in combinations(V,3) if is_tt(n,S,t)}
    first=(0,1,2)
    assert len(C)==21 and {tuple(sorted((a*x+b)%n for x in first)) for a in S for b in V}==set(C)
    R=E-C[first]
    for e,t in [((0,4),(0,3,4)),((0,5),(0,5,6))]:
        assert [u for u,F in C.items() if e in F and F<=R]==[t]
        R=R-C[t]
    assert (2,5) in R and not [u for u,F in C.items() if (2,5) in F and F<=R]
    cycle_set=set(combinations(V,3))-set(C)
    labels={(0,1,3),(0,1,5)}
    orbits=[{tuple(sorted((a*x+b)%n for x in r)) for a in S for b in V} for r in labels]
    assert all(len(K)==7 for K in orbits) and set.union(*orbits)==cycle_set
    return labels

def audit(n,folder):
    raw=folder.joinpath(f'exact-cover-{n}.actual.log').read_bytes()
    lines=raw.decode().splitlines()
    assert lines[-1]=='EXIT=0'
    receipts=[l for l in lines if l.startswith(('ORBIT ','OK ','MISS ','CAP '))]
    reported={}; full={}; leaves={}; missed=set(); count=0; sum_vis=0; largest_vis=0
    V=tuple(range(n));h=n//2;Et=set(combinations(V,2)); Nt=len(Et)//3
    for overall in receipts:
        lab,*a=overall.split(); p,z,*item=map(int,a); assert p==n
        if lab=='ORBIT':
            assert z not in reported and len(item)==1
            reported[z]=item[0];continue
        if lab=='MISS':
            assert n==7 and z==3 and item[:3]==[-1,-1,-1];missed.add(z);continue
        assert lab=='OK'
        lv=tuple(item[:3]); rows,visits,k=item[3:6]
        assert rows>0 and visits>0
        assert len(item)==6+3*k
        covered=set(); S=S_of(n,z)
        for j in range(6,len(item),3):
            t=tuple(item[j:j+3]);assert tuple(sorted(set(t)))==t and all(x in V for x in t)
            assert is_tt(n,S,t)
            for uv in combinations(t,2):
                assert uv not in covered;covered.add(uv)
        if lv==(-1,-1,-1):
            assert k==Nt and covered==Et and z not in full
            full[z]=k
        else:
            assert k==Nt-1 and covered==Et-set(combinations(lv,2)) and not is_tt(n,S,lv)
            assert (z,lv) not in leaves
            leaves[z,lv]=k
        count+=k;sum_vis+=visits;largest_vis=max(visits,largest_vis)
    allm=set(range(1<<h)); actual={}; dim1=0; inv=[]
    base=defaultdict(list)
    for a,b in combinations(V[1:],2):
        lens={min(a,n-a),min(b,n-b),min(b-a,n-b+a)}
        if len(lens)==3:base[sum(1<<(x-1) for x in lens)].append((0,a,b))
    while allm:
        z=min(allm)
        S=S_of(n,z)
        O={sum(1<<(d-1) for d in {(a*s)%n for s in S} if d<=h) for a in V[1:]}
        assert O<=allm
        actual[z]=len(O);allm-=O
        d=parity_kernel_dim(n,S);assert d==int(z==0);dim1+=d*len(O)
        if invariant_cover(n,S,base):inv.append(z)
    assert reported==actual
    if (h*(h+1)//2)&1:
        cyc={cyclic_class(t,n) for t in combinations(V,3) if not is_tt(n,S_of(n,0),t)}
        counted={cyclic_class(t,n) for z,t in leaves if z==0}
        assert counted==cyc and len(counted)==len(leaves)
        assert set(full)==set(actual)-{0} and not missed
    elif n==7:
        assert set(full)=={0} and missed=={3} and set(leaves)=={(3,x) for x in paley_proof()}
    else:
        assert set(full)==set(actual) and not missed and not leaves
    expected=sha256(('\n'.join(receipts)+'\n').encode()).hexdigest()
    print(f'n={n} masks={1<<h} orbits={len(actual)} full={len(full)} cyclic-leave-witnesses={len(leaves)}')
    print(f'  invariant-complete={len(inv)} orbits, {sum(actual[z] for z in inv)} masks; nonzero-invariant-cocycles={dim1} masks')
    print(f'  literal TT3 rows={count} search-nodes={sum_vis} max-search-nodes={largest_vis} receipts_sha256={expected}')

if __name__=='__main__':
    folder=Path(sys.argv[1]) if len(sys.argv)>1 else Path('.')
    for n in (7,13,19,31,37):audit(n,folder)
    print('EXIT0 all literal coverage and multiplier orbits; no CAP accepted')
