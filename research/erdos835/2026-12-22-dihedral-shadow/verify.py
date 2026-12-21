from itertools import combinations
from collections import Counter
from functools import lru_cache
P=17
N=16
def neg(e): return tuple(sorted((-x)%P for x in e))
def get_edge(a,b):return tuple(sorted((a,b)))
def orbit(e):return min(e,neg(e))
def dist(a,b):return min((a-b)%P,(b-a)%P)
edge_orbits=sorted({orbit(e) for e in combinations(range(1,P),2) if e!=neg(e)})
ix={e:i for i,e in enumerate(edge_orbits)}
full=(1<<56)-1
assert len(ix)==56
def st(V,d,m):
    if not V:
        yield (m,())
        return
    a,*VV=V
    for b in VV:
        t=dist(a,b)
        if (d>>t)&1 or (a+b)%P==0:continue
        for mv,rest in st(tuple(z for z in VV if z!=b),d|(1<<t), m | (1<<ix[orbit((a,b))])):yield mv,((a,b),)+rest
ex={};cnt=Counter()
for m, E in st(tuple(range(1,17)),0,0):
    cnt[m]+=1;ex.setdefault(m,E)
def scale(t,m):
    return sum(1<<ix[orbit(tuple(sorted(x*t%P for x in e)))] for i,e in enumerate(edge_orbits) if (m>>i)&1)
@lru_cache(None)
def canon(m):return min(scale(t,m) for t in range(1,9))
dist_reps=sorted(set(map(canon,cnt)))
print("starters",sum(cnt.values()),"masks",len(cnt),"scaling",len(dist_reps),Counter(cnt.values()),flush=True)
def trican(t):return min(tuple(sorted((x+y)%P for x in t)) for y in range(P))
all_orb=sorted({trican(t) for t in combinations(range(P),3)})
ap={trican((0,i,P-i)) for i in range(1,9)}
assert len(ap)==8
tri_classes=sorted({min(t,trican(neg(t))) for t in all_orb if t not in ap})
assert len(tri_classes)==16
class_idx={t:i for i,t in enumerate(tri_classes)}
tri_options=[]
for T in combinations(range(1,17),3):
    if T!=min(T,neg(T)):continue
    tc=trican(T)
    if tc in ap:continue
    E=list(combinations(T,2))
    if any(e==neg(e) for e in E):continue
    em=sum(1<<ix[orbit(e)] for e in E)
    assert em.bit_count()==3
    tri_options.append((T,em,56+class_idx[min(tc,trican(neg(tc)))]))
print("tri options",len(tri_options),flush=True)
assert (sum(cnt.values()),len(cnt),len(dist_reps),len(tri_options))==(2240,912,116,176)
def solve(m,lim=2_000_000):
    options=[(t,s|(1<<c)) for t,s,c in tri_options if not m&s]
    cols=[0]*72
    for k,(_,s) in enumerate(options):
        while s:
            q=s&-s;s-=q;cols[q.bit_length()-1]|=1<<k
    kill=[]
    for _,s in options:
        bad=0
        while s:q=s&-s;s-=q;bad|=cols[q.bit_length()-1]
        kill.append(bad)
    nodes=0;chosen=[]
    def dfs(left,avail):
        nonlocal nodes
        nodes+=1
        if nodes>lim:raise TimeoutError
        if not left:return True
        bc=100;curr=left;best=0
        while curr:
            q=curr&-curr;curr-=q
            cand=cols[q.bit_length()-1]&avail; c=cand.bit_count()
            if c<bc:best,bc=cand,c
            if bc==0:return False
        while best:
            bb=best&-best;best-=bb;j=bb.bit_length()-1; chosen.append(options[j][0])
            if dfs(left^options[j][1],avail&~kill[j]):return True
            chosen.pop()
        return False
    try:v=dfs(((1<<72)-1)^m,(1<<len(options))-1)
    except TimeoutError:v=None
    return v,nodes,len(options),chosen if v else None

# Validate a literal representative for EVERY scale class after the search.
for m in dist_reps:
    ok,_,_,ans=solve(m)
    assert ok
    Q=[(0,i,17-i) for i in range(1,9)]+ans+[neg(t) for t in ans]
    E=Counter(e for t in Q for e in combinations(t,2))
    expected=Counter({e:1 for e in combinations(range(17),2)
                      if 0 in e or (e!=neg(e) and not ((m>>ix[orbit(e)])&1)) or e==neg(e)})
    # Reflection-invariant antipodal pairs are covered by their forced
    # triples through 0, so no antipodal pair is missing from the leave.
    assert E==expected
    assert len(Q)==40 and len(set(map(trican,Q)))==40
    assert set(Q)==set(map(neg,Q))
print("all mirrored-starter scale classes have exact local completions",len(dist_reps),flush=True)

# Cover by seven symmetric starter pairs.
def covering_starters():
    masks=sorted(ex)
    loc=[[m for m in masks if (m>>i)&1] for i in range(56)]
    nodes=0
    def dfs(left):
        nonlocal nodes
        nodes+=1
        if not left:return ()
        mins=None
        s=left
        while s:
            q=s&-s;s-=q;c=[m for m in loc[q.bit_length()-1] if left&m==m]
            if not c:return None
            if mins is None or len(c)<len(mins):mins=c
        for m in mins:
            a=dfs(left^m)
            if a is not None:return (m,)+a
        return None
    ans=dfs(full)
    return ans,nodes
chosen,nodes=covering_starters()
assert chosen is not None and len(chosen)==7
print("symmetric scaffold",list(map(hex,chosen)),nodes,flush=True)
AP=tuple((0,i,17-i) for i in range(1,9))
PS=tuple((17+2*i,18+2*i) for i in range(7))
F=set(range(17,32))
M={31:tuple((i,17-i) for i in range(1,9))}
T={}
for (i,j),mask in zip(PS,chosen):
    M[i]=ex[mask];M[j]=tuple(map(neg,M[i]))
    ok,nc,_,R=solve(mask)
    assert ok
    Q=AP+tuple(R)+tuple(map(neg,R))
    assert len(Q)==40 and len(set(map(trican,Q)))==40
    have=Counter(e for t in Q for e in combinations(t,2))
    assert have==Counter({e:1 for e in combinations(range(17),2) if e not in set(M[i]+M[j])})
    T[i,j]=Q
B0=[tuple(sorted(F|{0}))]+[tuple(sorted((F-{i})|set(e))) for i in sorted(F) for e in M[i]]
B0+=[tuple(sorted((F-set(pair))|set(t))) for pair,Q in T.items() for t in Q]
assert len(B0)==401 and len(set(B0))==401
def tr(B,d):return tuple(sorted((a+d)%P if a<P else a for a in B))
def refl(B):return tuple(sorted((-a)%P if a<P else (17+((a-17)^1) if a!=31 else 31) for a in B))
assert {refl(B) for B in B0}==set(B0)
c={};S={}
for color in range(17):
    for A in B0:
        B=tr(A,color);assert B not in c
        c[B]=color
        for d in range(16):
            star=B[:d]+B[d+1:]
            assert ((star,color) not in S)
            S[star,color]=B
assert all(c[refl(B)]==(-t)%P and c[tr(B,1)]==(t+1)%P for B,t in c.items())
lower=[A for A in set(U for U,x in S) if sum(i<17 for i in A)<=1]
complete=sum(all((A,c) in S for c in range(17)) for A in set(U for U,x in S))
assert (len(c),len(S),complete,len(lower))==(6817,109072,1208,256)
print("partial color, star incidences, complete stars, restricted low-layer stars",len(c),len(S),complete,len(lower),flush=True)

# Necessary-and-sufficient exact covers at order 20 or 21 with a reflection.
def qp(r):
    V=tuple(range(P+r-1))
    perm={k:(-k)%P if k<P else (P+((k-P)^1) if ((k-P)^1)<r-1 else k) for k in V}
    def s(A):return tuple(sorted(perm[k] for k in A))
    def z(A):return min(A,s(A))
    def o(A):return min(tr(A,d) for d in range(P))
    def h(A):return min(o(A),o(s(A)))
    B=list(combinations(V,r))
    W=set(b for b in B if s(b)==b)
    old=set(u for b in W for u in combinations(b,r-1))
    assert len(old)==r*len(W)
    wo={h(b) for b in W}
    assert len(wo)==len(W)
    classes={h(b) for b in B}-wo
    left={z(u) for u in combinations(V,r-1) if u not in old}
    assert all(s(u)!=u for u in left)
    O=[];have=Counter()
    for b in B:
        bs=s(b)
        if b>=bs:continue
        q=h(b)
        if q in wo:continue
        db=set(combinations(b,r-1));ds=set(combinations(bs,r-1))
        if db&ds or old&(db|ds):continue
        rows={z(u) for u in db|ds}
        assert len(rows)==r and rows<=left
        O.append((b,tuple(rows),q))
        have[q]+=1
    assert set(have)==classes
    # Test the reduction modulo 2 (a relaxation only).
    idx={u:i for i,u in enumerate(sorted(left))}
    ic={q:i+len(left) for i,q in enumerate(sorted(classes))}
    dim=len(O); R=[1<<dim]*(len(left)+len(classes))
    for j,(_,rows,q) in enumerate(O):
        for i in [idx[u] for u in rows]+[ic[q]]:R[i]|=1<<j
    span={}
    for ii,h in enumerate(R):
        while h & ((1<<dim)-1):
            p=(h&-h).bit_length()-1
            if p not in span:
                span[p]=h;break
            h^=span[p]
        else:
            if h:
                print("parity obstruction",r,ii,len(span),flush=True)
                break
    else:print("parity feasible",r,len(span),len(R)-len(span),flush=True)
    totals=(len(B),len(W),len(left),len(classes),len(O),len(span))
    assert totals=={4:(4845,45,480,120,1464,487),5:(20349,45,2880,576,8776,2722)}[r]
    print("derived",r,len(B),len(W),len(left),len(classes),len(O),sorted(Counter(have.values()).items()),flush=True)
for r in (4,5):qp(r)
