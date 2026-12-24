#!/usr/bin/env python3
"""A007030 near-extremal independence census, with two map encodings.
Run: python3 -I -B census.py [max_core=11] [both|flip|map]
No network, caches, or package dependencies.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from hashlib import sha256
from time import monotonic
import json, sys

def edge(a,b): return (a,b) if a<b else (b,a)
def tri(a,b,c): return tuple(sorted((a,b,c)))
def pedges(p): return tuple(edge(p[i-1],x) for i,x in enumerate(p))
def cycmin(p):
    # Vertices are distinct; rotate the unique minimum and choose direction.
    i=p.index(min(p)); u=p[i:]+p[:i]
    return min(u,(u[0],)+u[:0:-1])
def face_inc(F):
    D=defaultdict(list)
    for i,f in enumerate(F):
        for e in pedges(f): D[e].append(i)
    assert all(len(v)==2 for v in D.values())
    return D
def cantri(F,n,want=False):
    F=tuple(F); opp={}
    adj=[set() for _ in range(n)]
    for i,(a,b,c) in enumerate(F):
        for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
            adj[x].add(y); adj[y].add(x)
            e=edge(x,y)
            opp.setdefault(e,[]).append((i,z))
    assert len(opp)==3*n-6 and len(F)==2*n-4
    d=[len(x) for x in adj]
    color=[(d[i],tuple(sorted(d[j] for j in adj[i]))) for i in range(n)]
    roots=[];lo=None
    for i,f in enumerate(F):
        for p in permutations(f):
            sig=tuple(color[x] for x in p)
            if lo is None or sig<lo:lo=sig;roots=[]
            if sig==lo:roots.append((i,p))
    best=None; maps=[]
    for i,p in roots:
        lab=[-1]*n
        for j,x in enumerate(p):lab[x]=j
        todo=[(i,*p)];seen=1<<i; nv=3
        for k,a,b,c in todo:
            for x,y in ((a,b),(b,c),(c,a)):
                l,r=opp[edge(x,y)]
                j,z=r if l[0]==k else l
                if (seen>>j)&1:continue
                seen|=1<<j;todo.append((j,x,y,z))
                if lab[z]<0:lab[z]=nv;nv+=1
        assert nv==n and len(todo)==len(F)
        code=tuple(sorted(tri(lab[x],lab[y],lab[z]) for x,y,z in F))
        if best is None or code<best:best=code;maps=[]
        if code==best and want:maps.append(tuple(lab))
    if want:return best,tuple(maps)
    return best

def polygon(F,ids):
    cnt=Counter(e for j in ids for e in pedges(F[j]))
    A=defaultdict(list)
    for (a,b),c in cnt.items():
        if c==1:A[a].append(b); A[b].append(a)
    if len(A)!=len(ids)+2 or any(len(w)!=2 for w in A.values()):return None
    if len(cnt)!=2*len(ids)+1 or max(cnt.values())>2:return None
    if set(A)!={v for j in ids for v in F[j]}:return None
    p=[min(A)]
    while True:
        a,b=A[p[-1]]
        z=b if len(p)>1 and a==p[-2] else a
        if z in p:
            return cycmin(tuple(p)) if z==p[0] and len(p)==len(A) else None
        p.append(z)
def patches(F):
    D=face_inc(F)
    A=[[] for _ in F]
    for e,(i,j) in D.items():A[i].append((j,e));A[j].append((i,e))
    out=[((i,),f,()) for i,f in enumerate(F)]
    for e,L in D.items():
        p=polygon(F,L);assert p is not None
        out.append((tuple(sorted(L)),p,(e,)))
    for i,L in enumerate(A):
        for (j,e),(k,d) in combinations(L,2):
            ids=tuple(sorted((i,j,k)));p=polygon(F,ids)
            if p and k!=j:out.append((ids,p,tuple(sorted((d,e)))))
    assert len(set(ids for ids,_,_ in out))==len(out)
    return D,out

def make_cores(maxN):
    D={4:[tuple(combinations(range(4),3))]}
    for n in range(4,maxN):
        out=set()
        for F in D[n]:
            _,H=patches(F)
            for ids,p,_ in H:
                G=[f for j,f in enumerate(F) if j not in ids]+[tri(a,b,n) for a,b in pedges(p)]
                out.add(cantri(G,n+1))
        D[n+1]=sorted(out)
        print("cores",n+1,len(out),flush=True)
    return D
def configs(F,D,H,e):
    quads=[(ids,p,h) for ids,p,h in H if len(ids)==2]
    if e==0:
        yield "",(),(),()
    elif e==1:
        for f in F:yield "T",(),(f,),()
        for ids,p,h in quads:yield "Q",h,(),((ids,p),)
    elif e==2:
        for f,g in combinations(F,2):yield "TT",(),(f,g),()
        for ids,p,h in quads:
            for j,f in enumerate(F):
                if j not in ids:yield "QT",h,(f,),((ids,p),)
        for (ia,a,h),(ib,b,g) in combinations(quads,2):
            if not set(ia).intersection(ib):yield "QQ",tuple(sorted(h+g)),(),((ia,a),(ib,b))
        for ids,p,h in H:
            if len(ids)==3:yield "P",h,(),((ids,p),)

def transform(s,v,P):
    return tuple(sorted(edge(P[a],P[b]) for a,b in s)),tuple(sorted(tri(P[a],P[b],P[c]) for a,b,c in v))
def orbit(s,v,maps):return min(transform(s,v,p) for p in maps)

def crossflip(F,n,Tindex):
    # One source triangulation of the full DSU; cache each within-core flip.
    D,H=patches(F);adj={}
    for x,(a,b) in D.items():
        u=next(v for v in F[a] if v not in x);v=next(v for v in F[b] if v not in x)
        y=edge(u,v)
        if y in D:continue
        G=tuple(f for i,f in enumerate(F) if i not in (a,b))+(tri(x[0],u,v),tri(x[1],u,v))
        nf,maps=cantri(G,n,True);j=Tindex[nf]
        adj[x]=(y,j,maps[0])
    return adj
class DSU:
    def __init__(self,n):self.p=list(range(n));self.h=[1]*n
    def find(self,i):
        while self.p[i]!=i:
            self.p[i]=self.p[self.p[i]];i=self.p[i]
        return i
    def union(self,i,j):
        i,j=self.find(i),self.find(j)
        if i!=j:
            if self.h[i]<self.h[j]:i,j=j,i
            self.p[j]=i;self.h[i]+=self.h[j]
def flip_count(C,n,requested):
    idx={F:i for i,F in enumerate(C)}
    maps=[cantri(F,n,True)[1] for F in C]
    out=[]; adj=[]
    for i,F in enumerate(C):
        A=crossflip(F,n,idx)
        # Adjacencies do not depend on the slack.
        adj.append(A)
    for e in requested:
        nodes={};types=[]
        for j,F in enumerate(C):
            D,H=patches(F)
            for typ,s,v,_ in configs(F,D,H,e):
                key=(j,*orbit(s,v,maps[j]))
                if key not in nodes:
                    nodes[key]=len(types);types.append(typ)
                else:assert types[nodes[key]]==typ
        U=DSU(len(types)); flipedges=0; fixed=0; inflip=0
        for (i,s,v),k in nodes.items():
            for x in s:
                if x not in adj[i]:
                    if e==1:inflip+=1
                    continue
                y,j,mp=adj[i][x]
                ss=tuple(sorted(tuple(d for d in s if d!=x)+(y,)))
                t,w=transform(ss,v,mp)
                k2=nodes[(j,*orbit(t,w,maps[j]))]
                assert types[k]==types[k2]
                U.union(k,k2);flipedges+=1
                if k==k2:fixed+=1
        counts=Counter(t for j,t in enumerate(types) if U.find(j)==j)
        if e==1:
            assert counts['Q']*2==2*inflip+flipedges+fixed
        out.append((counts,Counter(types),flipedges,inflip,fixed))
    return out
def canmap(n,P):
    """Polygonal map: root each directed boundary edge of each coloured face,
    traverse dual across edges, then encode sorted remapped cyclic faces.
    Different from completion-orbit/flip DSU; no triangulation data retained."""
    A=[set() for _ in range(n)];D=defaultdict(list)
    F=[f for c,f in P];cs=[c for c,f in P]
    for i,f in enumerate(F):
        for a,b in pedges(f):
            A[a].add(b);A[b].add(a);D[(a,b)].append(i)
    assert all(len(v)==2 for v in D.values())
    deg=list(map(len,A))
    t=[(deg[i],tuple(sorted(deg[j] for j in A[i]))) for i in range(n)]
    # Precompute all reorientations using the verified cyclic boundary.
    order={}
    roots=[];lo=None
    for j,(c,f) in enumerate(P):
        for p in (f,f[::-1]):
            for i,a in enumerate(p):
                z=p[i:]+p[:i]
                order[(j,a,z[1])]=z
                key=(len(z),c,t[a],t[z[1]],t[z[2]])
                if lo is None or key<lo:lo=key;roots=[]
                if key==lo:roots.append((j,z))
    best=None
    for j,z in roots:
        lab=[-1]*n; nv=0;seen=1<<j;todo=[(j,z)]
        for i,fc in todo:
            for a in fc:
                if lab[a]<0:lab[a]=nv;nv+=1
            for a,b in zip(fc,fc[1:]+fc[:1]):
                x,y=D[edge(a,b)];l=y if x==i else x
                if (seen>>l)&1:continue
                seen|=1<<l;todo.append((l,order[(l,b,a)]))
        assert nv==n and len(todo)==len(F)
        seq=sorted((c,cycmin(tuple(lab[x] for x in f))) for c,f in P)
        code=bytes(x for c,f in seq for x in (c,len(f),*f))
        if best is None or code<best:best=code
    return best
def map_count(C,n,requested):
    sets={e:defaultdict(set) for e in requested};raw={e:Counter() for e in requested}
    for F in C:
        D,H=patches(F)
        for e in requested:
            for typ,s,v,p in configs(F,D,H,e):
                kill={i for ids,poly in p for i in ids}
                P=[(int(f in v),f) for i,f in enumerate(F) if i not in kill]+[(0,poly) for ids,poly in p]
                assert len(P)==2*n-4-len(s)
                sets[e][typ].add(canmap(n,P));raw[e][typ]+=1
    return [(Counter({k:len(v) for k,v in sets[e].items()}),raw[e]) for e in requested]
def pointed(C,n):
    k=0
    for F in C:
        _,maps=cantri(F,n,True)
        A={(f,e) for f in F for e in pedges(f)}
        s=set()
        for f,(a,b) in A:
            v=min((tri(*(p[i] for i in f)),edge(p[a],p[b])) for p in maps)
            s.add(v)
        k+=len(s)
    return k

def main():
    mx=int(sys.argv[1]) if len(sys.argv)>1 else 11
    mode=sys.argv[2] if len(sys.argv)>2 else "both"
    assert mode in ("both","map","flip") and 6<=mx<=11
    C=make_cores(mx);S=[]
    for n in range(6,mx+1):
        start=monotonic()
        rs=[0,1,2]
        a=flip_count(C[n],n,rs) if mode!="map" else None
        print("flip-done",n,round(monotonic()-start,2),flush=True) if a else None
        b=map_count(C[n],n,rs) if mode!="flip" else None
        d=pointed(C[n-1],n-1)
        for e in rs:
            if a and b:assert a[e][0]==b[e][0],(n,e,a[e][0],b[e][0])
            f=(a or b)[e][0]; total=sum(f.values())
            N=3*n-4-e;k=2*n-4-e
            s={"N":N,"alpha":k,"core":n,"slack":e,"marked":dict(sorted(f.items())),
               "all_marked":total,"double":d if e==2 else 0,"unmarked":total-(d if e==2 else 0)}
            if a:
                s["completion_orbits"]=dict(sorted(a[e][1].items()));s["flip_attempts"]=a[e][2]
                if e==1:s["quadrangle_unflippable"]=a[e][3];s["quadrangle_self_flips"]=a[e][4]
            if b:s["raw"]=dict(sorted(b[e][1].items()))
            S.append(s);print(json.dumps(s,sort_keys=True),flush=True)
    witness=[(s["N"],s["alpha"],s["core"],s["slack"],s["marked"],s["double"],s["unmarked"]) for s in sorted(S,key=lambda s:s["N"])]
    assert next(s[-1] for s in witness if s[0]==18)==1566
    print("canonical-table SHA256",sha256(json.dumps(witness,separators=(",",":"),sort_keys=True).encode()).hexdigest(),flush=True)
if __name__=="__main__":main()
