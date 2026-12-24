from itertools import combinations_with_replacement, product
from collections import defaultdict, Counter
from functools import lru_cache
import sys
from time import monotonic
profiles=list(combinations_with_replacement((8,16,24),3))
Y=7; Z=24
pc=int.bit_count
@lru_cache(None)
def cand(edge,opp):
    # vertices 0,1,2 in Y, 3,4 in Z; z=5 implied
    X=[0]*5
    for on,(a,b) in zip(edge,((0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4))):
        if on:X[a]|=1<<b;X[b]|=1<<a
    forbidden=0
    for x in opp:
        if pc(x)==1:forbidden|=x
    allowed=[]
    for T in range(32):
        if T&forbidden or any((T>>u)&1 and X[u]&T for u in range(5)):continue
        dm=5+sum(bool(T&x) for x in opp)-pc(T&7)
        if dm>5:continue
        allowed.append((T,dm))
    groups=defaultdict(list)
    for W in combinations_with_replacement(allowed,4):
        if sum(dm==5 for _,dm in W)>1:continue
        S=(0,)+tuple(T for T,_ in W)
        if 24 in opp and sum(bool(T&24) for T in S)!=1:continue
        sig=tuple(sum(T>>i&1 for T in S) for i in range(5))
        groups[sig].append(S)
    return groups
def expose(edge,pt,qt,P,Q):
    # p0..p4,q0..q4 nonz, P_z 10..12, Q_z 13..15, X 16..21.
    T=P+Q+tuple(32|m for m in pt+qt)
    E=[]
    for i in range(16):
        for j in range(i+1,16):
            if ((i in (0,1,2,3,4,10,11,12))!=(j in (0,1,2,3,4,10,11,12))) and not T[i]&T[j]:
                E.append((i,j))
        E.extend((i,16+j) for j in range(6) if T[i]>>j&1)
    E.extend((16+a,16+b) for on,(a,b) in zip(edge,((0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4))) if on)
    E.extend(((16,21),(17,21),(18,21)))
    A=[0]*22
    for a,b in E:A[a]|=1<<b;A[b]|=1<<a
    # By construction triangle-free, but check independently.
    assert all(not A[a]&A[b] for a,b in E)
    assert tuple(map(pc,A))==(8,)*10+(7,)*9+(8,)*2+(9,)
    bad=[(a,b) for a in range(22) for b in range(a+1,22) if not ((A[a]>>b&1) or A[a]&A[b])]
    if bad:return 'unsaturated',bad
    D=list(map(pc,A))
    if any(sum(D[b] for b in range(22) if A[a]>>b&1)>67 for a in range(22)):return 'neighbor_sum',None
    M=tuple(range(10))+(19,20); L=tuple(range(10,19))
    ME=tuple((M.index(a),M.index(b)) for a,b in E if a in M and b in M)
    LC=tuple(sum(1<<i for i,m in enumerate(M) if A[l]>>m&1) for l in L)
    assert len(ME)==21 and all(pc(c)==6 for c in LC)
    def loss(b):
        return sum(((b>>a)^(b>>c))&1==0 for a,c in ME)+sum(min(pc(b&c),7-pc(b&c)) for c in LC)
    best=min((loss(k),k) for k in range(4096))
    return 'valid',best
stat=Counter()
av=monotonic()
for edge in product((0,1),repeat=7):
    if edge[-1] and any(edge[i] and edge[i+3] for i in range(3)):continue
    deg=(edge[0]+edge[3],edge[1]+edge[4],edge[2]+edge[5],sum(edge[:3])+edge[-1],sum(edge[3:6])+edge[-1])
    for pt in profiles:
      for qt in profiles:
        if edge[-1] and 24 in pt+qt:continue
        cap=tuple((6 if i<3 else 8)-deg[i]-sum(T>>i&1 for T in pt+qt) for i in range(5))
        if min(cap)<0:continue
        l,r=cand(edge,qt),cand(edge,pt)
        stat['structural_profiles']+=1
        for pl,Ps in l.items():
            Qs=r.get(tuple(cap[i]-pl[i] for i in range(5)))
            if not Qs:continue
            for P in Ps:
                for Q in Qs:
                    stat['column_degree_pairs']+=1
                    if any(sum(bool(T&U) for U in Q+qt)!=pc(T) for T in P):continue
                    if any(sum(bool(T&U) for U in P+pt)!=pc(T) for T in Q):continue
                    stat['all_row_degrees']+=1
                    status,best=expose(edge,pt,qt,P,Q)
                    stat[status]+=1
                    if status=='unsaturated' and '--explain' in sys.argv:
                        print('candidate',edge,pt,qt,P,Q,'first_unsat',best[0], 'unsat_count', len(best),flush=True)
                    if status=='valid':
                        stat['cut'+str(best[0])]+=1
                        if best[0]>=17:print('BAD',edge,pt,qt,P,Q,best,flush=True)
print(stat,monotonic()-av,flush=True)
