#!/usr/bin/env python3
"""Exact type closure and independent stable-merge replay (stdlib only)."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial

def bitids(b):
    while b:
        low = b & -b
        yield low.bit_length() - 1
        b ^= low

def types(n):
    return tuple(combinations_with_replacement(range(n + 1), n))

def threshold(x, y):
    return tuple(sum(v <= u for v in y) for u in x)

def strict_pairs(n):
    for xp in combinations(range(2*n), n):
        xps = set(xp)
        yp = tuple(j for j in range(2*n) if j not in xps)
        yield tuple(xp), yp

def interval_table(n, ts, idx):
    table = [[0] * len(ts) for _ in ts]
    for a, f in enumerate(ts):
        for b, g in enumerate(ts):
            ext = (0,) + g + (n,)
            bands = tuple(range(ext[k], ext[k+1]+1) for k in f)
            for h in product(*bands):
                if all(x <= y for x,y in zip(h,h[1:])):
                    table[a][b] |= 1 << idx[h]
    return table

def merge_table(n, ts, idx, check_compress):
    table = [[0] * len(ts) for _ in ts]
    levels = {}
    K = 0
    for xp in combinations(range(3*n), n):
        xr = set(xp)
        spare = tuple(j for j in range(3*n) if j not in xr)
        for yp in combinations(spare, n):
            yr = set(yp)
            zp = tuple(j for j in spare if j not in yr)
            profile = (threshold(xp,yp),threshold(yp,zp),threshold(xp,zp))
            i,j,k = tuple(idx[v] for v in profile)
            assert not (table[i][j] >> k & 1)
            table[i][j] |= 1<<k
            colours = tuple(0 if t in xr else 1 if t in yr else 2 for t in range(3*n))
            p=[0]
            for a,b in zip(colours,colours[1:]):
                p.append(p[-1]+(a<b))
            if check_compress:
                x,y,z=tuple(tuple(p[i] for i in w) for w in (xp,yp,zp))
                assert (threshold(x,y),threshold(y,z),threshold(x,z)) == profile
            levels[i,j,k]=1+p[-1]
            K+=1
    assert K == factorial(3*n)//factorial(n)**3
    return table, levels

def diagonal(n, idx):
    assert n>0
    # Positive compositions of n are exactly the possible equal-value blocks.
    D=0
    for breaks in range(1<<(n-1)):
        a=tuple(sum((breaks>>j)&1 for j in range(i)) for i in range(n))
        D|=1<<idx[threshold(a,a)]
    assert D.bit_count()==2**(n-1)
    return D

def saturate(S,A,tab,forbid):
    # All pair products are checked as soon as their second operand is inserted.
    while A & ~S:
        if A & forbid:
            return None
        t=(A & ~S) & -(A & ~S); i=t.bit_length()-1; S|=t
        for j in bitids(S):
            A|=tab[i][j] | tab[j][i]
    return S if not (A & forbid) else None

def split_search(tab, forbidden):
    U=(1<<len(tab))-1
    def go(S,F):
        b=(U&~(F|S))
        if not b:
            yield S
            return
        b &= -b
        yield from go(S,F|b)
        T=saturate(S,b,tab,F)
        if T is not None:
            yield from go(T,F)
    return set(go(0,forbidden))

def generator_search(tab, forbidden):
    # Independent listing: grow by closing any extra generator, deduplicating
    # completed closed families. No branching on excluded variables.
    queue=[0]
    seen={0}
    U=(1<<len(tab))-1
    for S in queue:
        for k in bitids(U & ~(S|forbidden)):
            T=S|(1<<k)
            while not T&forbidden:
                prev=T
                pairs=tuple(bitids(prev))
                for x in pairs:
                    for y in pairs:
                        T|=tab[x][y]
                if T==prev:
                    if T not in seen:
                        seen.add(T)
                        queue.append(T)
                    break
    return seen

def finite_tuple_table(n,m,ts,idx):
    X=tuple(combinations_with_replacement(range(m),n))
    ix=[[idx[threshold(x,y)] for y in X] for x in X]
    got={(ix[a][b],ix[b][c],ix[a][c])
         for a,b,c in product(range(len(X)),repeat=3)}
    return got, len(X)**3

def main():
    expected=[(2,2,2),(7,5,5),(40,19,14),(596,248,42)]
    for n in range(1,5):
        ts=types(n); T={v:k for k,v in enumerate(ts)}; N=len(ts)
        assert N==comb(2*n,n)
        assert {threshold(x,y) for x,y in strict_pairs(n)}==set(ts)
        A=interval_table(n,ts,T)
        B,L=merge_table(n,ts,T,True)
        assert A==B
        D=diagonal(n,T)
        F=split_search(A,D)
        G=generator_search(B,D)
        assert F==G
        if n<=3:
            elig=tuple(bitids(((1<<N)-1)&~D))
            brute=set()
            for j in range(1<<len(elig)):
                z=sum(1<<elig[k] for k in bitids(j))
                a=tuple(bitids(z))
                if all(B[x][y]&~z==0 for x in a for y in a):
                    brute.add(z)
            assert brute==F
        uppers=[sum(1<<k for k,v in enumerate(ts) if v[i]<=i) for i in range(n)]
        assert len(set(uppers))==n
        assert all(any(S&~U==0 for U in uppers) for S in F)
        assert all(U in F for U in uppers)
        assert all(not any(U!=V and U&~V==0 for V in uppers) for U in uppers)
        lower=[sum(1<<i for i,w in enumerate(ts) if all(a<=b for a,b in zip(w,v))) for v in ts]
        pos=sum(all(lower[i]&~S==0 for i in bitids(S)) for S in F)
        conj=sum(S==0 or any(lower[i]==S for i in bitids(S)) for S in F)
        assert (len(F),pos,conj)==expected[n-1]
        vmax=max((v for (i,j,k),v in L.items() if i!=j or j!=k),default=0)
        assert vmax<=2*n
        if n>=2:
            ident=tuple(range(n))
            H=list(ident);H[1]=0;H=tuple(H)
            S=sum(1<<i for i,v in enumerate(ts) if v!=H and all(a<=b for a,b in zip(v,ident)))
            faults={t:v for t,v in L.items() if S>>t[0]&1 and S>>t[1]&1 and not S>>t[2]&1}
            assert faults=={(T[ident],T[ident],T[H]):2*n}
        direct=0
        if n<=3:
            for m in range(1,2*n+2):
                V,s=finite_tuple_table(n,m,ts,T)
                assert V=={a for a,v in L.items() if v<=m}
                direct+=s
        print('n',n,'types',N,'merge triples',len(L),'families',len(F),'positive',pos,
              'conjunction or empty',conj,'maximal',n,'tuple triples',direct,flush=True)
    # All-n proof is in PROOF.md; this stronger finite spot check uses only
    # explicit witnesses, not the full 3-colour catalogue at larger n.
    for n in range(2,301):
        for k in {1,n-1,n//2}:
            word=[c for _ in range(n) for c in range(3)]
            word[3*k-1:3*k+1]=[0,2] # Z_(k-1), X_k -> X_k,Z_(k-1)
            r=[0]
            for a,b in zip(word,word[1:]):
                r.append(r[-1]+(a<b))
            assert r[-1]+1==2*n
            x,y,z=tuple(tuple(r[j] for j,c in enumerate(word) if c==i) for i in range(3))
            ident=tuple(range(n)); H=list(ident); H[k]-=1
            assert threshold(x,y)==threshold(y,z)==ident
            assert threshold(x,z)==tuple(H)
    print('sharp explicit witness checked through n=300')

if __name__=='__main__':
    main()
