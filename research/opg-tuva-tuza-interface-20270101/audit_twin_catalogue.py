#!/usr/bin/env python3
"""Independent certificate search and literal validation using McKay graph6 data."""
import sys
import itertools
import collections
from hashlib import sha256

def edges(n):
    return [(i,j) for j in range(n) for i in range(j)]

def graph6(row,n):
    assert row[0] == 63+n and len(row) == 1+(n*(n-1)//2+5)//6
    B=0
    for i in range(n*(n-1)//2):
        v=row[1+i//6]-63
        assert 0<=v<64
        if (v>>(5-i%6))&1: B|=1<<i
    return B

def prepare(n,adjacent):
    m=n+2; E=edges(m); ES=edges(n); q=len(ES); pe=(1<<q)-1
    bits={e:1<<i for i,e in enumerate(E)}
    full=(1<<len(E))-1; spokes=full^pe
    if not adjacent:spokes^=bits[n,n+1]
    V=[sum(bits[e] for e in E if i in e) for i in range(m)]
    T=[]
    on=collections.defaultdict(list)
    for a,b,c in itertools.combinations(range(m),3):
        es=[bits[a,b],bits[a,c],bits[b,c]]; mask=sum(es)
        T.append((a,b,c,mask))
        for z in es:on[z].append(mask)
    induced=[(U,sum(1<<i for i,(a,b) in enumerate(ES) if not(U>>a&1 or U>>b&1))) for U in range(1<<n)]
    induced.sort(key=lambda v:v[0].bit_count())

    def small_cover(F):
        return next(U for U,I in induced if not(F&I))

    def find_pack(D,target):
        dead=set();work=0; W=[]
        def rec(G,targ):
            nonlocal work
            work+=1
            if not targ:return True
            if G.bit_count()<3*targ:return False
            degrees=[(G&M).bit_count() for M in V]
            if sum(x//2 for x in degrees)<3*targ:return False
            key=G,targ
            if key in dead:return False
            v=min((u for u,d in enumerate(degrees) if d),key=lambda u:degrees[u])
            available=G&V[v]
            e=available&-available
            choices=[h for h in on[e] if h&G==h]
            # Prefer triangles that remove edges through high-degree vertices.
            choices.sort(key=lambda h:sum(d for d,M in zip(degrees,V) if h&M),reverse=True)
            for Q in choices:
                W.append(Q)
                if rec(G^Q,targ-1):return True
                W.pop()
            if rec(G^e,targ):return True
            dead.add(key);return False
        return rec(spokes|D,target),W,work

    def explore(H):
        near=[0,H]
        # Search by possible covering spoke endpoints first (different order from the JS search).
        for U in range(1<<n):
            if U.bit_count()<=2:
                near.append(H & sum(1<<i for i,(a,b) in enumerate(ES) if U>>a&1 or U>>b&1))
        constellations=[]
        for a in range(n):
            star=H & sum(1<<i for i,(v,w) in enumerate(ES) if v==a or w==a)
            for drop in range(q):
                if star>>drop&1:constellations.append(star^(1<<drop))
            F=star
            while F:
                constellations.append(F);F=(F-1)&star
        if not adjacent: near+=constellations
        history=set(); work=0; ntry=0
        def tryF(F):
            nonlocal work,ntry
            if F in history:return None
            history.add(F);ntry+=1
            D=H^F; U=small_cover(F)
            C=D|(bits[n,n+1] if adjacent else 0)
            for a in range(n):
                if U>>a&1:C|=bits[a,n]|bits[a,n+1]
            p=(C.bit_count()+1)//2
            ok,W,steps=find_pack(D,p);work+=steps
            if not ok:return None
            graph=H|spokes;used=0
            for Q in W:
                assert Q & graph==Q and not(Q & used) and (Q & pe & ~C)==0
                used|=Q
            assert C & graph==C and C.bit_count()<=2*len(W)
            for a,b,c,Q in T:
                if c>=n and Q&graph==Q:assert Q&C
            return F,ntry,work
        for F in near:
            z=tryF(F)
            if z is not None:return z
        F=H
        while F:
            z=tryF(F)
            if z is not None:return z
            F=(F-1)&H
        return None
    return explore

def main():
    n=int(sys.argv[1]);adjacent=sys.argv[2]=='adjacent'
    path=sys.argv[3];explore=prepare(n,adjacent)
    d=sha256(); total=tries=visits=paid=hard=0
    with open(path,'rb') as f:
        for row in f:
            d.update(row)
            H=graph6(row.strip(),n)
            r=explore(H)
            assert r is not None,(row,H,total)
            F,ntry,work=r
            total+=1;tries+=ntry;visits+=work;paid+=F==0;hard=max(hard,ntry)
    assert total=={7:1044,8:12346}[n]
    print(f'N={n} adjacent={adjacent} inputs={total} SHA256={d.hexdigest()}')
    print(f'validated={total} all_paid={paid} cover_candidates={tries} worst={hard} search_nodes={visits}')
if __name__=='__main__':main()
