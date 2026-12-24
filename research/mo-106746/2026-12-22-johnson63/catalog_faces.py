#!/usr/bin/env python3
"""Independent triangle-incidence exact search for the two J(6,3) root types."""
from itertools import combinations, permutations
from collections import Counter, defaultdict, deque
from math import comb
import hashlib,json,time

verts = tuple(combinations(range(6),3))
ix = {v:i for i,v in enumerate(verts)}
edges = tuple((i,j) for i,j in combinations(range(20),2) if len(set(verts[i]) & set(verts[j]))==2)
edge_id = {e:i for i,e in enumerate(edges)}
tris = tuple(t for t in combinations(range(20),3) if all(e in edge_id for e in combinations(t,2)))
tri_id = {t:i for i,t in enumerate(tris)}
uses = tuple(tuple(i for i,t in enumerate(tris) if set(e)<=set(t)) for e in edges)
assert len(verts)==20 and len(edges)==90 and len(tris)==120 and set(map(len,uses))=={4}
near = tuple({u if v==i else v for u,v in edges if i in (u,v)} for i in range(20))
roots=((1,2,3,6,4,5,11,12,10),(1,2,3,6,5,11,12,10,4))

def link_paths_ok(x):
    links = [defaultdict(list) for _ in range(20)]
    for a,b,c in (tris[i] for i,z in enumerate(x) if z==1):
        for j,u,v in ((a,b,c),(b,a,c),(c,a,b)):
            links[j][u].append(v)
            links[j][v].append(u)
    for j in range(20):
        d=links[j]
        seen=set()
        for w in d:
            if w in seen: continue
            fringe=[w]; seen.add(w); n=0; closed=True
            while fringe:
                u=fringe.pop(); n+=1
                if len(d[u])!=2: closed=False
                for v in d[u]:
                    if v not in seen: seen.add(v); fringe.append(v)
            if closed and n < 9: return False
    return True

def scan(x):
    global explored
    explored+=1
    while True:
        changed=False; opts=[]
        for e,F in enumerate(uses):
            m=2-sum(x[i]==1 for i in F)
            a=tuple(i for i in F if x[i]<0)
            if m<0 or m>len(a): return
            if not a: continue
            if m in (0,len(a)):
                for i in a: x[i]=int(m>0)
                changed=True
            else:
                opts.append((comb(len(a),m),e,m,a))
        if not changed: break
    if not link_paths_ok(x): return
    if not opts:
        assert all(z>=0 for z in x)
        yield tuple(tris[i] for i,z in enumerate(x) if z==1)
        return
    _,e,m,a=min(opts)
    for yes in combinations(a,m):
        y=x.copy()
        for i in a:y[i]=int(i in yes)
        yield from scan(y)

def seed(root):
    yes={tuple(sorted((0,root[i],root[(i+1)%9]))) for i in range(9)}
    return [int(t in yes) if 0 in t else -1 for t in tris]

def induced(t,e):
    a,b,c=t
    return e in ((a,b),(b,c),(c,a))

def verify(F):
    assert len(F)==60 and len(set(F))==60 and set(F)<=set(tris)
    flags=[[] for _ in edges]
    link=[defaultdict(list) for _ in verts]
    for i,t in enumerate(F):
        for e in combinations(t,2):
            flags[edge_id[e]].append((i,induced(t,e)))
        a,b,c=t
        for j,u,v in ((a,b,c),(b,a,c),(c,a,b)):
            link[j][u].append(v); link[j][v].append(u)
    for u,d in enumerate(link):
        assert set(d)==near[u] and all(len(ns)==2 and ns[0]!=ns[1] for ns in d.values())
        seen=set(); todo=[min(d)]
        while todo:
            p=todo.pop()
            if p not in seen: seen.add(p); todo.extend(d[p])
        assert len(seen)==9
    dual=[[] for _ in F]
    for f in flags:
        assert len(f)==2
        (a,s),(b,t)=f
        dual[a].append((b,s==t)); dual[b].append((a,s==t))
    signs={0:False}; todo=[0]; conflict=False
    while todo:
        a=todo.pop()
        for b,flip in dual[a]:
            z=signs[a]^flip
            if b not in signs: signs[b]=z; todo.append(b)
            elif signs[b]!=z: conflict=True
    assert len(signs)==60
    return not conflict

def perm(p):
    return tuple(ix[tuple(sorted(p[j] for j in v))] for v in verts)
def im(p,F):
    return tuple(sorted(tuple(sorted(p[j] for j in t)) for t in F))
comp=tuple(ix[tuple(sorted(set(range(6))-set(v)))] for v in verts)
group={q for p in permutations(range(6)) for r in [perm(p)] for q in (r,tuple(comp[j] for j in r))}
assert len(group)==1440
stab={p for p in group if p[0]==0}
def normlink(r):
    i=r.index(min(r)); r=r[i:]+r[:i]
    return min(r,r[:1]+r[:0:-1])
allF=set()
allCounts=[]
for root in roots:
    explored=0
    F=set(scan(seed(root)))
    assert len(F)==4
    assert all(not verify(f) for f in F)
    orbit={normlink(tuple(p[j] for j in root)) for p in stab}
    print('root',root,'stabilizer orbit',len(orbit),'direct-search nodes',explored,'solutions',len(F),flush=True)
    allCounts.append(len(F)*len(orbit))
    allF.update(im(p,f) for p in stab for f in F)
assert len(allF)==sum(allCounts)==192
assert sum(verify(f) for f in allF)==0
todo=set(allF)
orbits=[]
while todo:
    f=min(todo)
    O={im(p,f) for p in group}
    assert O<=todo
    orbits.append(len(O)); todo.difference_update(O)
assert sorted(orbits)==[12,60,120]
raw=json.dumps(sorted(allF),separators=(',',':')).encode()
print('cross-check: 192 closed triangulations, all nonorientable; orbits',sorted(orbits))
print('canonical sorted face catalog SHA-256:',hashlib.sha256(raw).hexdigest())
