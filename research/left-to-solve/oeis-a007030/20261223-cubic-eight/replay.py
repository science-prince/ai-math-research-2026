#!/usr/bin/env python3
"""Exact census. No dependencies or network. Python assertions should be enabled."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import random

TET=((0,1,2),(0,2,3),(0,3,1),(1,3,2))
def tri(a,b,c):
    return min((a,b,c),(b,c,a),(c,a,b))

def rotation(F,n):
    succ=[{} for _ in range(n)]
    for a,b,c in F:
        for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
            assert y not in succ[x]
            succ[x][y]=z
    R=[]
    for row in succ:
        a=min(row); q=[a]; b=row[a]
        while b!=a:
            q.append(b); b=row[b]
        assert len(q)==len(row)>=3
        R.append(tuple(q))
    return tuple(R)

def rooted(R,v,w):
    order=[v,w]; new={v:0,w:1}; roots=[w,v]; code=[]
    for i,u in enumerate(order):
        row=R[u]; j=row.index(roots[i])
        for z in row[j:]+row[:j]:
            if z not in new:
                new[z]=len(order); order.append(z); roots.append(u)
            code.append(new[z])
        code.append(255)
    assert len(order)==len(R)
    return bytes(code),tuple(order)

def all_rooted(R):
    for rr in (R,tuple(row[::-1] for row in R)):
        for v,row in enumerate(rr):
            for w in row:
                yield rooted(rr,v,w)

def canon(R):
    return min(code for code,_ in all_rooted(R))

def gen(N):
    pool={canon(rotation(TET,4)):TET}
    counts=[len(pool)]
    for n in range(4,N):
        nxt={}
        for F in pool.values():
            for v,row in enumerate(rotation(F,n)):
                for i,j in combinations(range(len(row)),2):
                    a,b=row[i],row[j]
                    cut={tri(v,row[k],row[k+1]) for k in range(i,j)}
                    assert cut.issubset(F)
                    H=tuple(sorted((set(F)-cut) |
                       {tri(*(n if t==v else t for t in f)) for f in cut} |
                       {tri(v,a,n),tri(n,b,v)}))
                    assert len(H)==2*(n+1)-4
                    code=canon(rotation(H,n+1))
                    nxt.setdefault(code,H)
        pool=nxt; counts.append(len(pool))
    assert counts==[1,1,2,5,14,50,233][:N-3]
    return sorted(pool.items()),counts

def edge(a,b):
    return tuple(sorted((a,b)))

def cycle_list(R):
    n=len(R)
    def extend(path,U):
        if not U:
            if 0 in R[path[-1]] and path[1]<path[-1]:
                yield tuple(path)
            return
        for v in R[path[-1]]:
            if U>>v&1:
                yield from extend(path+[v],U^(1<<v))
    yield from extend([0],((1<<n)-1)^1)

def cycle_data(F,C):
    n=len(C)
    ed={edge(C[i-1],C[i]):i for i in range(n)}
    incid=[tuple(ed[e] for e in (edge(a,b),edge(a,c),edge(b,c))
                 if e in ed) for a,b,c in F]
    assert all(len(x)<=2 for x in incid)
    ear={}
    for i,x in enumerate(incid):
        if len(x)==2:
            a,b=sorted(x)
            assert (b-a==1 or a==0 and b==n-1) and (a,b) not in ear
            ear[(a,b)]=i
    root=list(range(n))
    def find(i):
        while i!=root[i]:
            i=root[i]
        return i
    for a,b in ear:
        root[find(a)]=find(b)
    comp={}
    for j in range(n):
        comp.setdefault(find(j),[])
    for i,x in enumerate(incid):
        if x:
            comp[find(x[0])].append(i)
    if len(ear)==n:
        assert len(comp)==1 and len(next(iter(comp.values())))==n
        obstruction=[]
    else:
        obstruction=list(comp.values())
        cc=Counter(find(j) for j in range(n))
        assert all(len(comp[z])==r+1 for z,r in cc.items())
    return incid,obstruction,len(ear)==n

def bmks(n,k):
    return [sum(1<<j for j in I) for I in combinations(range(n),k)]

def mapped(m,p):
    out=0
    while m:
        b=m&-m; m^=b; out|=1<<p[b.bit_length()-1]
    return out

def group(R,F):
    key,base=rooted(R,0,R[0][0])
    target={tuple(sorted(f)):i for i,f in enumerate(F)}
    A=set()
    for c,other in all_rooted(R):
        if c==key:
            vp=dict(zip(base,other))
            A.add(tuple(target[tuple(sorted(vp[x] for x in f))] for f in F))
    assert tuple(range(len(F))) in A
    return sorted(A)

def graph_group(R,F):
    """Second automorphism test ignoring rotations; exact adjacency backtracking."""
    n=len(R)
    adj=list(map(set,R))
    profiles=[(len(q),tuple(sorted(len(R[j]) for j in q))) for q in R]
    C=[[j for j in range(n) if profiles[i]==profiles[j]] for i in range(n)]
    order=sorted(range(n),key=lambda i:(len(C[i]),-len(R[i]),i))
    A=set(); vmap={}
    target={tuple(sorted(f)):i for i,f in enumerate(F)}
    def dfs(i,unused):
        if i==n:
            A.add(tuple(target[tuple(sorted(vmap[v] for v in f))] for f in F))
            return
        v=order[i]
        for w in C[v]:
            if (unused>>w&1) and all((j in adj[v])==(z in adj[w]) for j,z in vmap.items()):
                vmap[v]=w
                dfs(i+1,unused^(1<<w))
                del vmap[v]
    dfs(0,(1<<n)-1)
    return sorted(A)

def indep_tail(R,F,bit,M,k):
    """For t=9,10, bits index mark sets whose expansion has alpha >= t."""
    n=len(R)
    target=[9,10]
    tails=[0,0]
    for I in range(1,1<<n):
        U=[i for i in range(n) if I>>i&1]
        if len(U)+k<9 or any(I>>j&1 for i in U for j in R[i]):
            continue
        cap=len(U)+k-9
        coeff=[M]+[0]*cap
        for j,f in enumerate(F):
            if any(I>>v&1 for v in f):
                b=bit[j]
                coeff=[(z&~b)|((coeff[t-1]&b) if t else 0) for t,z in enumerate(coeff)]
        upto=0
        for t,z in enumerate(coeff):
            upto|=z
            for i,a in enumerate(target):
                if t==len(U)+k-a:
                    tails[i]|=upto
    if k>=9:
        tails[0]=M
    if k>=10:
        tails[1]=M
    return tails

def alpha_expansion(R,F,m):
    A=[sum(1<<x for x in q) for q in R]
    for i,f in enumerate(F):
        if m>>i&1:
            w=len(A)
            A.append(sum(1<<x for x in f))
            for j in f: A[j]|=1<<w
    memo={0:0}
    def mis(U):
        if U in memo: return memo[U]
        b=U&-U; v=b.bit_length()-1; U0=U^b
        ans=max(mis(U0),1+mis(U0&~A[v]))
        memo[U]=ans
        return ans
    return mis((1<<len(A))-1)

def match(incid,m):
    items=sorted([incid[i] for i in range(len(incid)) if m>>i&1],key=len)
    def f(i,u):
        return i==len(items) or any(not u>>j&1 and f(i+1,u|(1<<j)) for j in items[i])
    return f(0,0)

def cycle_on_expansion(R,F,m):
    A=[sum(1<<x for x in q) for q in R]
    for i,f in enumerate(F):
        if m>>i&1:
            w=len(A)
            A.append(sum(1<<x for x in f))
            for j in f:
                A[j]|=1<<w
    n=len(A)
    # Memoized subset reachability, independent of the core cycle algorithm.
    memo={}
    def reach(v,U):
        if not U:
            return bool(A[v]&1)
        key=(v,U)
        if key in memo:
            return memo[key]
        p=A[v]&U; ok=False
        while p:
            b=p&-p; p^=b
            if reach(b.bit_length()-1,U^b):
                ok=True; break
        memo[key]=ok
        return ok
    return reach(0,((1<<n)-1)^1)

def count_core(F,R,k,rng,deep=False):
    nf=len(F); lim=1<<nf
    M=(1<<lim)-1
    bit=[(M//((1<<(1<<i))+1))<<(1<<i) for i in range(nf)]
    good=M
    for v,row in enumerate(R):
        if len(row)==3:
            flt=0
            for j,f in enumerate(F):
                if v in f: flt|=bit[j]
            good &= flt
    tabs=[]; direct_tests=0; match_tests=0; cyc_count=0; cyc_full=0; lift=0
    masks=bmks(nf,k)
    def clear_with(bits,J):
        reject=M
        for j in J: reject&=bit[j]
        return bits&~reject
    # A bit at index S in lift records whether some fixed core cycle lifts.
    for C in cycle_list(R):
        cyc_count+=1
        incid,blocked,full=cycle_data(F,C)
        cyc_full+=full
        X=good
        for j,x in enumerate(incid):
            if not x: X&=~bit[j]
        for force_all in blocked:
            X=clear_with(X,force_all)
        # Independent exact assignment DP for every face mask, not just fixed k.
        # Shift the bit at S to S union {f} only when f is absent from S.
        matchable=1
        for e in range(len(C)):
            base=matchable
            for f,es in enumerate(incid):
                if e in es:
                    matchable |= (base&~bit[f]) << (1<<f)
        assert X == (matchable&good), (F,C)
        lift |= X
        if deep:
            for m in rng.sample(masks,min(4,len(masks))):
                direct_valid=all(len(row)>3 or any(m>>j&1 and v in f for j,f in enumerate(F))
                                 for v,row in enumerate(R))
                assert bool((X>>(m))&1)==(direct_valid and match(incid,m)), (F,C,m)
                match_tests+=1
    G=group(R,F)
    assert G==graph_group(R,F)
    at9,at10=indep_tail(R,F,bit,M,k)
    assert at10&~at9==0
    Nb=(lim+7)//8
    gbytes=good.to_bytes(Nb,'little'); hbytes=lift.to_bytes(Nb,'little')
    def inside(B,m):
        return B[m>>3]>>(m&7)&1
    a9bytes=at9.to_bytes(Nb,'little'); a10bytes=at10.to_bytes(Nb,'little')
    def arank(m): return 8+inside(a9bytes,m)+inside(a10bytes,m)
    elig=[m for m in masks if inside(gbytes,m)]
    fix0=len(elig); fix1=sum(inside(hbytes,m) for m in elig)
    if len(G)==1:
        rep=elig; a,b=fix0,fix1
    else:
        remaining=set(elig)
        rep=[]
        # Direct orbit partition and independent Burnside sum.
        while remaining:
            m=remaining.pop()
            orb={mapped(m,p) for p in G}
            assert min(inside(gbytes,x) for x in orb)==1
            assert min(inside(hbytes,x) for x in orb)==max(inside(hbytes,x) for x in orb)
            rep.append(min(orb))
            remaining.difference_update(orb)
        a=len(rep); b=sum(inside(hbytes,m) for m in rep)
        fixed=[(fix0,fix1)]
        for p in G:
            if p==tuple(range(nf)): continue
            Q=[m for m in elig if mapped(m,p)==m]
            fixed.append((len(Q),sum(inside(hbytes,m) for m in Q)))
        assert sum(x for x,y in fixed)==a*len(G)
        assert sum(y for x,y in fixed)==b*len(G)
    by_alpha=Counter((arank(m),inside(hbytes,m)) for m in rep)
    assert not by_alpha[(10,1)]
    if deep and rep:
        yes=[m for m in rep if inside(hbytes,m)]
        no=[m for m in rep if not inside(hbytes,m)]
        for group0 in (yes,no):
            if group0:
                m=rng.choice(group0)
                assert cycle_on_expansion(R,F,m)==bool(inside(hbytes,m)), (F,m)
                assert alpha_expansion(R,F,m)==arank(m), (F,m)
                direct_tests+=1
    return (len(G),cyc_count,cyc_full,fix0,fix1,a,b,match_tests,direct_tests,
            *(by_alpha[(a,h)] for a in (8,9,10) for h in (0,1)))

def main():
    pool,counts=gen(10)
    print('core counts n=4..10:',*counts,flush=True)
    rng=random.Random(730008)
    records=[]
    for i,(code,F) in enumerate(pool):
        R=rotation(F,10)
        r=count_core(F,R,8,rng,True)
        records.append((code.hex(),r))
    roll=sha256()
    sums=[sum(r[i] for c,r in records) for i in range(15)]
    for code,r in records:
        roll.update((code+' '+','.join(map(str,r))+'\n').encode())
    print('10-core group order sum, total core cycles, full ear rings:',*sums[:3])
    print('marked-sets labeled, liftable:',*sums[3:5])
    print('n=18 exactly-eight-cubic isoclasses total, Hamiltonian, non-Hamiltonian:',sums[5],sums[6],sums[5]-sums[6])
    print('full per-cycle face-mask DP comparisons:',sums[1], 'x',1<<16)
    print('independent matching and original-cycle-and-alpha checks:',*sums[7:9])
    print('alpha 8,9,10 classes [nonham,ham] each:',*sums[9:])
    print('10-core ledger SHA256:',roll.hexdigest())
    for m,k in ((8,10),(9,9)):
        rr=[count_core(F,rotation(F,m),k,rng) for _,F in gen(m)[0]]
        all0=sum(r[5] for r in rr); ham=sum(r[6] for r in rr)
        cats=[sum(r[j] for r in rr) for j in range(9,15)]
        print(f'cross-check n=18 exactly {k} cubic: total {all0}, Hamiltonian {ham}, non-Hamiltonian {all0-ham}, alpha split {cats}')
if __name__=='__main__':
    main()
