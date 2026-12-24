from itertools import combinations_with_replacement as cwr, combinations, product, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
import sys
pc=int.bit_count
def main(r):
 Y=(1<<r)-1; Z=31^Y
 pairs=tuple((a,b) for a,b in combinations(range(5),2) if b>=r)
 maps=tuple(tuple(a+b) for a in permutations(range(r)) for b in permutations(range(r,5)))
 sideMask=31
 @lru_cache(4096)
 def cand(masks,opp,n):
    # Degree in M of a row t = 8 - len(opp) + number of opposite z rows intersecting t - |t intersect Y|.
    budget=2-max(0,4-len(opp))
    if budget<0:return {}
    tails=tuple(sorted(set(opp)))
    # Exact opposite z-row degree: among 8 rows on this side, number hit = |v|+2.
    need=tuple(pc(v)+2-(8-n) for v in tails)
    if any(k<0 or k>=n for k in need):return {}
    allowed=[]
    for T in masks:
        span=tuple(int(bool(T&v)) for v in tails)
        if any(x>k for x,k in zip(span,need)):continue
        cost=max(0,4-len(opp)+sum(bool(T&v) for v in opp)-pc(T&Y))
        if cost<=budget:allowed.append((T,span,cost))
    result=defaultdict(list)
    def rec(j, rows, lim, budget):
        if not lim:
            if not any(rows[1]):
                S=(0,)+rows[0]
                sig=tuple(sum(T>>i&1 for T in S) for i in range(5))
                result[sig].append((S, union(S)))
            return
        for i in range(j,len(allowed)):
            T,s,c=allowed[i]
            if c<=budget and all(d<=want for d,want in zip(s,rows[1])):
                rec(i,(rows[0]+(T,),tuple(want-d for d,want in zip(s,rows[1]))),lim-1,budget-c)
    rec(0,((),need),n-1,budget)
    return result
 def union(S):
    u=0
    for m in S:u|=m
    return u
 def literal(X,pt,qt,P,Q):
    p,q=len(pt),len(qt)
    t=P+Q+tuple(32|m for m in pt+qt)
    Pset=set(range(len(P)))|set(range(len(P)+len(Q),len(P)+len(Q)+p))
    E=[]
    for a in range(16):
        for b in range(a+1,16):
            if ((a in Pset)!=(b in Pset)) and not t[a]&t[b]:E.append((a,b))
        E.extend((a,16+b) for b in range(6) if t[a]>>b&1)
    E.extend((16+a,16+b) for a,b in combinations(range(5),2) if X[a]>>b&1)
    E.extend((16+a,21) for a in range(r))
    A=[0]*22
    for a,b in E:A[a]|=1<<b;A[b]|=1<<a
    assert all(not A[a]&A[b] for a,b in E)
    assert tuple(map(pc,A))==(8,)*(16-p-q)+(7,)*(p+q+r)+(8,)*(5-r)+(9,)
    if any(not ((A[a]>>b&1) or A[a]&A[b]) for a,b in combinations(range(22),2)):
        return 'unsaturated',None
    # Stronger scope: do NOT assume original neighbor-degree inequality.
    M=tuple(i for i in range(22) if pc(A[i])==8)
    L=tuple(i for i in range(22) if pc(A[i])==7)
    ME=tuple((M.index(a),M.index(b)) for a,b in E if a in M and b in M)
    LC=tuple(sum(1<<i for i,m in enumerate(M) if A[l]>>m&1) for l in L)
    assert len(ME)==21 and all(pc(c)==6 for c in LC)
    def loss(b):
        return sum(((b>>a)^(b>>c))&1==0 for a,c in ME)+sum(min(pc(b&c),7-pc(b&c)) for c in LC)
    best=min((loss(k),k) for k in range(4096))
    return 'valid',best
 stat=Counter(); av=monotonic()
 for edge in product((0,1),repeat=len(pairs)):
    X=[0]*5
    for on,(a,b) in zip(edge,pairs):
        if on:X[a]|=1<<b;X[b]|=1<<a
    if any(X[a]>>b&1 and X[a]&X[b] for a,b in pairs):continue
    if any(tuple(X[a[i]]>>a[j]&1 for i,j in pairs)<edge for a in maps):continue
    stat['graph_classes']+=1
    masks=tuple(T for T in range(32) if all(not (T>>j&1 and X[j]&T) for j in range(5)))
    cent=tuple(T for T in masks if not T&Y)
    deg=tuple(map(pc,X))
    for p in range(2,8-r):
      q=9-r-p
      if p>q or q>7-r:continue
      ps=tuple((row,tuple(sum(T>>j&1 for T in row) for j in range(5)),union(row))
               for row in cwr((T for T in cent if pc(T)+2>=q),p))
      qs=tuple((row,tuple(sum(T>>j&1 for T in row) for j in range(5)),union(row))
               for row in cwr((T for T in cent if pc(T)+2>=p),q))
      for (pt,pz,pu),(qt,qz,qu) in product(ps,qs):
        cap=tuple((6 if j<r else 8)-deg[j]-pz[j]-qz[j] for j in range(5))
        if min(cap)<0 or any(cap[j]<(not (pu>>j&1))+(not (qu>>j&1)) for j in range(5)):continue
        l,rr=cand(masks,qt,8-p),cand(masks,pt,8-q)
        stat['structural_profiles']+=1
        for pl,Ps in l.items():
            if any(not (pu>>j&1) and pl[j]==0 for j in range(5)):continue
            sig=tuple(cap[j]-pl[j] for j in range(5))
            if any(not (qu>>j&1) and sig[j]<=0 for j in range(5)):continue
            Qs=rr.get(sig)
            if not Qs:continue
            for (P,pU),(Q,qU) in product(Ps,Qs):
                assert (pu|pU)==(qu|qU)==sideMask
                stat['column_degree_pairs']+=1
                if any(sum(bool(T&U) for U in Q+qt)!=pc(T) for T in P):continue
                if any(sum(bool(T&U) for U in P+pt)!=pc(T) for T in Q):continue
                stat['all_row_degrees']+=1
                result,best=literal(X,pt,qt,P,Q)
                stat[result]+=1
                if best:
                    stat['cut'+str(best[0])]+=1
                    if best[0]>=17:
                        print('BAD',r,edge,pt,qt,P,Q,best,flush=True)
 print('r=',r,stat,round(monotonic()-av,3),flush=True)
for r in map(int,sys.argv[1:]):main(r)
