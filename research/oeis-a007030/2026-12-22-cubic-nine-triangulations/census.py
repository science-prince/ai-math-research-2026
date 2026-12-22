"""A007030, order-18, exactly nine cubic vertices and alpha exactly nine.
Python 3.10+, stdlib; assertions enabled. No external graph data required.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations
from hashlib import sha256
import json

def edge(a, b):
    return tuple(sorted((a,b)))

def tri(a, b, c):
    return tuple(sorted((a,b,c)))

def directed(t):
    a,b,c=t
    return ((a,b,c),(b,c,a),(c,a,b))

def edge_faces(faces):
    ef=defaultdict(list)
    for i, f in enumerate(faces):
        for a,b,_ in directed(f):
            ef[edge(a,b)].append(i)
    return dict(ef)

def flag_encodings(faces, n):
    ef=edge_faces(faces)
    assert len(faces)==2*n-4 and len(ef)==3*n-6
    assert all(len(js)==2 for js in ef.values())
    for F in faces:
        for flag in permutations(F):
            order=list(flag)
            known=set(flag)
            todo=[flag]
            visited={F}
            for pending in todo:
                for a,b,c in directed(pending):
                    i,j=ef[edge(a,b)]
                    other=faces[j] if c in faces[i] else faces[i]
                    if other in visited: continue
                    visited.add(other)
                    d=next(v for v in other if v not in (a,b))
                    todo.append((a,b,d))
                    if d not in known:
                        order.append(d)
                        known.add(d)
            assert len(visited)==len(faces) and len(order)==n
            lab={v:i for i,v in enumerate(order)}
            yield tuple(sorted(tri(*(lab[a] for a in t)) for t in faces)), tuple(order)

def canonical(faces, n):
    return min(key for key,_ in flag_encodings(tuple(sorted(faces)),n))

def polygon(patch):
    ed=edge_faces(patch)
    # One cycle of boundary edges through all vertices, and the correct
    # interior edge count. For one to three triangles this is a disk.
    bd=tuple(e for e, js in ed.items() if len(js)==1)
    if len(bd)!=len(patch)+2 or len(ed)!=2*len(patch)+1: return
    deg=Counter(x for e in bd for x in e)
    if len(deg)!=len(bd) or set(deg)!={x for t in patch for x in t}: return
    if set(deg.values())!={2}: return
    reached={bd[0][0]}
    for _ in bd:
        for a,b in bd:
            if a in reached or b in reached: reached.update((a,b))
    if len(reached)==len(bd): return bd

def triangulations():
    pool={tuple(combinations(range(4),3))}
    sizes=[len(pool)]
    for n in range(4,9):
        nxt=set()
        for F in sorted(pool):
            for k in (1,2,3):
                for removed in combinations(F,k):
                    bd=polygon(removed)
                    if bd:
                        new=set(F)-set(removed)|{tri(a,b,n) for a,b in bd}
                        nxt.add(canonical(tuple(new),n+1))
        sizes.append(len(nxt))
        pool=nxt
    assert sizes==[1,1,2,5,14,50],sizes
    return sorted(pool),sizes

def face_perms(F):
    seq=list(flag_encodings(F,9))
    key, p0=min(seq)
    fids={f:i for i,f in enumerate(F)}
    out=set()
    for k,p in seq:
        if k!=key: continue
        move=dict(zip(p0,p))
        out.add(tuple(fids[tri(*(move[v] for v in f))] for f in F))
    assert tuple(range(14)) in out
    # Direct automorphism check for all maps lives in flag traversal.
    return sorted(out)

def move_mask(mask, p):
    result=0
    while mask:
        bit=mask & -mask
        result |= 1<<p[bit.bit_length()-1]
        mask-=bit
    return result

def canonical_masks(P):
    rest={sum(1<<p for p in J) for J in combinations(range(14),9)}
    while rest:
        mask=min(rest)
        rest.difference_update(move_mask(mask,p) for p in P)
        yield mask

def adj_masks(n, edges):
    a=[0]*n
    for u,v in edges:
        a[u]|=1<<v
        a[v]|=1<<u
    return a

def paths(start, rest, adj):
    u=start[-1]
    if not rest:
        if adj[u]&1 and start[1]<u: yield start
        return
    option=adj[u]&rest
    while option:
        v=option&-option
        yield from paths(start+(v.bit_length()-1,),rest^v,adj)
        option^=v

def core_cycles(adj):
    return list(paths((0,),510,adj))

def possible_marks(cycle,ef):
    options=[ef[edge(u,v)] for u,v in zip(cycle,cycle[1:]+cycle[:1])]
    states={0}
    for i,j in options:
        x,y=1<<i,1<<j
        states={t|v for t in states for v in (x,y) if not t&v}
    return states

def incidences(F):
    return [sum(1<<i for i,f in enumerate(F) if v in f) for v in range(9)]

def independent_rows(adj, inc):
    rows=[]
    for mask in range(512):
        cnt=mask.bit_count()
        if not cnt: continue
        union=0
        for v in range(9):
            if mask>>v&1:
                if adj[v]&mask: break
                union |= inc[v]
        else:
            rows.append((cnt,union))
    return rows

def full_adj(F,mark,ef):
    edges=set(ef)
    for i, j in enumerate(k for k in range(14) if mark>>k&1):
        edges.update(edge(v,9+i) for v in F[j])
    return adj_masks(18,edges)

def hamilton_direct(adj):
    # Independent replay on the 18-vertex graph; does not project to the
    # core, does allow core-core edges, and never uses face matchings.
    from functools import lru_cache
    @lru_cache(None)
    def visit(rem,u):
        if not rem: return bool(adj[u]&1)
        o=adj[u]&rem
        while o:
            b=o&-o
            if visit(rem^b,b.bit_length()-1): return True
            o^=b
        return False
    return visit((1<<18)-2,0)

def exact_alpha(adj):
    # Independent include/exclude replay on the full 18-vertex graph.
    from functools import lru_cache
    @lru_cache(None)
    def take(m):
        if not m:return 0
        b=m&-m; i=b.bit_length()-1; r=m^b
        return max(take(r),1+take(r&~adj[i]))
    return take((1<<18)-1)

def main():
    pool,sizes=triangulations()
    print("triangulations",sizes)
    totals=Counter()
    records=[]
    audited=Counter()
    first_bad=None
    for ci,F in enumerate(pool):
        ef=edge_faces(F)
        adj=adj_masks(9,ef)
        inc=incidences(F)
        cycles=core_cycles(adj)
        P=face_perms(F)
        covers=set().union(*(possible_marks(c,ef) for c in cycles))
        rows=independent_rows(adj,inc)
        C=[i for i,x in enumerate(adj) if x.bit_count()==3]
        stats=Counter()
        test_audit=set()
        for M in canonical_masks(P):
            stats['orbits']+=1
            if any(not M&inc[v] for v in C):
                stats['moreCubic']+=1
                continue
            item=(F,M)
            larger=any((M&touch).bit_count()<num for num,touch in rows)
            h=M in covers
            assert not (larger and h)
            kind='alpha10' if larger else ('hamiltonian' if h else 'nonhamiltonian')
            stats[kind]+=1
            records.append((item,kind))
            if first_bad is None and kind=='nonhamiltonian':
                first_bad=(ci,F,M)
            if kind not in test_audit and ci%3==0:
                test_audit.add(kind)
                adj18=full_adj(F,M,ef)
                assert sum(x.bit_count()==3 for x in adj18)==9
                assert exact_alpha(adj18)==(10 if larger else 9),(ci,M,kind)
                assert hamilton_direct(adj18)==h,(ci,M,kind)
                audited[kind]+=1
        # A second orbit count without using canonical_masks.
        burnside=sum(sum(move_mask(M,p)==M for M in
                         (sum(1<<i for i in J) for J in combinations(range(14),9)))
                      for p in P)
        assert burnside==len(P)*stats['orbits']
        totals.update(stats)
        print("core",ci,"aut",len(P),"core cycles",len(cycles),"stats",dict(sorted(stats.items())))
    assert totals == Counter(orbits=60822, moreCubic=3728, alpha10=774,
                             hamiltonian=16684, nonhamiltonian=39636)
    assert audited == Counter(alpha10=17, hamiltonian=17, nonhamiltonian=17)
    print("totals",dict(sorted(totals.items())))
    print("direct audited",dict(sorted(audited.items())))
    print("first nonhamiltonian",first_bad)
    digest=sha256(json.dumps(records,separators=(',',':')).encode()).hexdigest()
    assert digest=="2f83256959b1be31c5bf240ba1ef0f10e63867698b8b6862cdd5d98a0651b027"
    print("records digest",digest)

if __name__=="__main__":
    main()
