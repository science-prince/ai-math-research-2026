#!/usr/bin/env python3
"""Construct/check literal cover-and-packing certificates for split graphs with a K8."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
import random

C=tuple(range(8))
E=set(combinations(C,2))
F7=((0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5))
F8=((0,1,7),(0,2,3),(0,4,5),(1,2,4),(1,3,6),(2,5,6),(3,5,7),(4,6,7))
def edge(u,v): return tuple(sorted((u,v)))
def eds(t): return set(edge(u,v) for u,v in combinations(t,2))
def make_graph(N):
    return E | {(u,8+x) for x,S in enumerate(N) for u in S}
def triangles(N):
    return list(combinations(C,3))+[(u,v,8+x) for x,S in enumerate(N) for u,v in combinations(sorted(S),2)]
def verify(N,F,P):
    graph=make_graph(N); T={tuple(sorted(t)) for t in triangles(N)}
    assert F <= graph and len(F)<=2*len(P),(len(F),len(P))
    assert all(F & eds(t) for t in T)
    used=set()
    for t in P:
        t=tuple(sorted(t)); assert t in T and not (used & eds(t)),(t,P)
        used |= eds(t)
    return len(T)

def shadow(N):
    L={e:[] for e in E}
    for x,S in enumerate(N):
        for e in combinations(sorted(S),2): L[e].append(x)
    return L

def max_sh_match(Q):
    @lru_cache(None)
    def rec(rem):
        if rem==0:return ()
        i=(rem&-rem).bit_length()-1
        rem^=1<<i
        best=rec(rem)
        for j in range(i+1,8):
            if rem>>j&1 and (i,j) in Q:
                cand=((i,j),)+rec(rem^(1<<j))
                if len(cand)>len(best):best=cand
        return best
    return rec(255)

def clique8_pack(L):
    Q={e for e in L if L[e]}
    M=list(max_sh_match(Q)); mm=len(M)
    rem=[u for u in C if all(u not in e for e in M)]
    M0=M+[edge(*rem[j:j+2]) for j in range(0,len(rem),2)]
    old=sorted(E-set().union(*map(eds,F8)))
    assert len(old)==4 and len({i for e in old for i in e})==8
    perm=dict(zip((i for e in old for i in e),(i for e in M0 for i in e)))
    P=[tuple(perm[u] for u in t) for t in F8]
    P += [(*e,8+L[e][0]) for e in M]
    return mm,P

def star(v,B,L):
    adj={u:L[edge(u,v)] for u in B}
    by_x={}
    def dfs(u,seen):
        for x in adj[u]:
            if x in seen: continue
            seen.add(x)
            if x not in by_x or dfs(by_x[x],seen):
                by_x[x]=u; return True
        return False
    for u in B: dfs(u,set())
    by_u={u:x for x,u in by_x.items()}
    # Konig cover: alternate from unmatched left endpoints.
    U=set(B)-by_u.keys(); X=set()
    todo=list(U)
    while todo:
        u=todo.pop()
        for x in adj[u]:
            if x!=by_u.get(u) and x not in X:
                X.add(x); w=by_x[x]
                if w not in U: U.add(w); todo.append(w)
    cover={edge(v,u) for u in B if u not in U}|{edge(v,8+x) for x in X}
    assert len(cover)==len(by_u)
    return by_u,cover

def cutcover(N,L,A,selected='shadow'):
    A=set(A); B=set(C)-A
    F={e for e in E if ((e[0] in A)==(e[1] in A))}
    if selected=='shadow':
        F|={e for e in E-F if L[e]}
    else:
        old=set(F)
        for v in A: F |= star(v,sorted(B),L)[1]
        assert old<=F
    return F

def no_wedge_cover(N,v,by_u,R):
    U=set(C)-{v}
    adj={u:set() for u in U}
    for x,S in enumerate(R):
        for a,b in combinations(sorted(S),2):
            adj[a].add(b);adj[b].add(a)
    components=[]; unseen=set(U)
    while unseen:
        todo=[unseen.pop()]; B=set(todo)
        while todo:
            u=todo.pop()
            for w in adj[u]&unseen:
                B.add(w);unseen.remove(w);todo.append(w)
        components.append(B)
    A=set(sorted(U)[:3]);B=U-A
    F={e for e in E if v in e or ((e[0] in A)==(e[1] in A))}
    assert len(F)==16
    for group in components:
        if len(group)==2 and group&A and group&B:
            F.add(tuple(sorted(group)))
        if len(group)>=3:
            hits=[x for x,S in enumerate(R) if len(S&group)>=2]
            assert len(hits)==1 and R[hits[0]]==group
    used=set(by_u.values())
    for x,S in enumerate(R):
        if x not in used and len(S)<=2:continue  # no residual crossing or bought pair
        T=set(N[x])-{v}
        a,b=T&A,T&B
        F|={edge(u,8+x) for u in (a if len(a)<=len(b) else b)}
    assert len(F)<=19+len(by_u)
    return F

def solve(N):
    L=shadow(N); Q={e for e in E if L[e]}; m,P0=clique8_pack(L)
    if m<4:
        A=min((tuple(sorted(A)) for k in range(1,8) for A in combinations(C,k)),
              key=lambda A:len(cutcover(N,L,A)))
        return cutcover(N,L,A),P0,'shadow-'+str(m)
    stars=[star(v,[u for u in C if u!=v],L) for v in C]
    v=max(C,key=lambda v:len(stars[v][0])); by_u,SC=stars[v]; r=len(by_u)
    if r<=4:
        return cutcover(N,L,[0,1],selected='stars'),P0,'small-star'
    U=sorted(set(C)-{v})
    P=[(v,u,8+x) for u,x in by_u.items()]
    if r==7:return set(E),P+[tuple(U[i] for i in t) for t in F7],'star-7'
    leaf={x:u for u,x in by_u.items()}
    R=[set(S)-({v,leaf[x]} if x in leaf else {v}) for x,S in enumerate(N)]
    LL={e:[] for e in combinations(U,2)}
    for x,S in enumerate(R):
        for e in combinations(sorted(S),2):LL[e].append(x)
    for b in U:
        for a,c in combinations((u for u in U if u!=b),2):
            for x in LL[edge(a,b)]:
                for y in LL[edge(b,c)]:
                    if x==y:continue
                    perm=[a,b,c]+[u for u in U if u not in (a,b,c)]
                    W=[tuple(perm[i] for i in t) for t in F7[1:]]
                    F=set(E) if r==6 else {e for e in E if v not in e}|SC
                    return F,P+W+[(a,b,8+x),(b,c,8+y)],'wedge-'+str(r)
    F=no_wedge_cover(N,v,by_u,R)
    return F,P+[tuple(U[i] for i in t) for t in F7],'mono-'+str(r)

def main():
    rng=random.Random(101202701)
    fixtures=[[],[{0,i} for i in range(1,8)],
              [{i,j} for i,j in E if i<2],
              [{i,j} for i,j in E if i<3],
              [{i,j} for i,j in E if i>=1],
              [set(C)]*4]
    for r in (5,6,7):
        N=[{0,u} for u in range(1,r+1)]+[set(range(1,8))]
        fixtures += [N, N+[{1,2}]]
    count=Counter(); maxratio=(0,1); nt=0
    for i,N in enumerate(fixtures):
        F,P,kind=solve(N); nt+=verify(N,F,P);count[kind]+=1
        print('fixture',i,kind,'cover',len(F),'packing',len(P))
    for i in range(960):
        k=rng.randrange(0,25)
        D=(.18,.36,.68,.9)[i%4]
        N=[{u for u in C if rng.random()<D} for _ in range(k)]
        if i%7==0 and N: N += [set(N[0]) for _ in range(i%16)]
        F,P,kind=solve(N); nt+=verify(N,F,P);count[kind]+=1
        if len(F)*maxratio[1]>len(P)*maxratio[0]:maxratio=len(F),len(P)
    print('literal witnesses',sum(count.values()),'family',sorted(count.items()),
          'triangle incidences scanned',nt,'largest certificate ratio',maxratio)
if __name__=='__main__':main()
