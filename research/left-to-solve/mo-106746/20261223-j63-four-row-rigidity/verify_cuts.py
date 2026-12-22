#!/usr/bin/env python3
"""Exact replay using literal directed edges, not the Lean dart encoding."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json

rows = [[5,6,3,1,2,11,12,10,4],[8,7,4,10,13,2,0,3,14],[9,3,15,11,0,1,13,7,5],[1,0,6,12,15,2,9,8,14],[0,10,1,7,16,17,8,6,5],[2,7,9,4,6,0,11,16,18],[0,5,4,8,9,18,17,12,3],[1,8,19,9,5,2,13,16,4],[14,3,9,6,4,17,19,7,1],[5,7,19,15,18,6,8,3,2],[17,16,11,13,1,4,0,12,14],[18,12,0,2,15,13,10,16,5],[0,11,18,15,3,6,17,14,10],[1,10,11,15,14,19,16,7,2],[1,3,8,10,12,17,19,13,15],[14,13,11,2,3,12,18,9,19],[5,11,10,17,4,7,13,19,18],[14,12,6,18,19,8,4,16,10],[5,16,19,17,6,9,15,12,11],[15,9,7,8,17,18,16,13,14]]
verts = list(combinations(range(6),3))
n = len(verts)
assert n == len(rows) == 20
D = {(u,v) for u,v in combinations(range(n),2)
     if len(set(verts[u]).intersection(verts[v])) == 2}
D |= {(v,u) for u,v in D}
assert len(D) == 180
for u in range(n):
    assert len(rows[u]) == len(set(rows[u])) == 9
    assert set(rows[u]) == {v for a,v in D if a == u}
next_link = {(u,v): z for u,row in enumerate(rows)
             for v,z in zip(row,row[1:]+row[:1])}
face = {(u,v): (v,next_link[v,u]) for u,v in D}
assert set(face.values()) == D

def cycles(permutation):
    assert set(permutation) == set(permutation.values())
    unused = set(permutation)
    out = []
    while unused:
        d = start = min(unused)
        walk = []
        while d in unused:
            walk.append(d)
            unused.remove(d)
            d = permutation[d]
        assert d == start
        out.append(walk)
    return out

ref = cycles(face)
assert Counter(map(len,ref)) == {3:54,9:2}
assert n-len(D)//2+len(ref) == 2-2*8


THETA = {tuple(map(int,k.split(','))): pairs for k,pairs in {"0,1,2,10":[[0,5],[9,13],[18,24]],"0,1,10,11":[[0,6],[9,16],[90,95]],"0,1,10,14":[[0,4],[9,13],[127,130]],"0,2,3,5":[[0,3],[18,23],[46,50]],"0,3,12,14":[[0,3],[27,31],[126,129]],"0,5,10,11":[[0,6],[50,52],[99,106]],"1,7,13,14":[[9,11],[118,122],[127,132]],"2,5,11,13":[[18,22],[46,52],[99,105]],"3,5,6,9":[[27,30],[45,48],[54,56]],"3,9,14,15":[[27,32],[81,85],[126,132]],"4,5,7,8":[[36,40],[45,49],[63,65]],"4,5,10,16":[[36,38],[49,51],[145,149]],"5,6,12,18":[[48,51],[54,56],[108,111]],"5,7,16,19":[[45,51],[63,66],[145,150]],"5,9,18,19":[[45,51],[82,84],[163,168]],"6,8,14,17":[[54,58],[73,78],[126,129]],"8,9,14,19":[[72,75],[128,133],[171,175]],"8,9,18,19":[[72,79],[81,84],[162,168]],"9,17,18,19":[[81,84],[153,158],[162,168]],"10,13,14,16":[[90,92],[117,119],[130,132]],"11,12,14,15":[[99,101],[108,112],[129,132]],"14,16,17,19":[[129,132],[154,161],[176,179]]}.items()}
RANK = {tuple(map(int,k.split(','))): pairs for k,pairs in {"0,2,5,11":[[49,53],[49,47],[1,8],[20,25]],"1,10,13,14":[[128,132],[128,131],[9,16],[92,97]],"3,12,14,15":[[126,133],[126,129],[27,34],[110,114]],"4,5,7,16":[[50,51],[50,45],[36,43],[69,66]],"5,6,9,18":[[45,48],[45,52],[57,54],[89,84]],"8,14,17,19":[[127,134],[127,130],[73,80],[156,161]]}.items()}

def port(code):
    u,i = divmod(code,9)
    return u,rows[u][i]

def theta_test(white,pairs):
    pairs = [[port(i) for i in p] for p in pairs]
    assert len(pairs) == 3 and len({a[0] for a,b in pairs}) == 3
    assert all(a[0] == b[0] and a != b for a,b in pairs)
    keep = {i for p in pairs for i in p}
    W = [list(filter(keep.__contains__,w)) for w in white]
    W = [w for w in W if w]
    assert len(keep)==6 and len(W)==2 and sum(map(len,W))==6
    assert {d for w in W for d in w} == keep
    q = {a:b for w in W for a,b in zip(w,w[1:]+w[:1])}
    swap = {a:b for p in pairs for a,b in (p,p[::-1])}
    f = len(cycles({a:q[swap[a]] for a in keep}))
    assert f == 1 and len(pairs)+len(W)-len(keep)+f == 0
    return 1

def rank2_test(white,pairs):
    pqrs = [tuple(map(port,t)) for t in pairs]
    a,b,c,d = pqrs
    assert all(p[0] != p[1] and p[0][0]==p[1][0] for p in pqrs)
    assert a[0][0]==b[0][0] and len({a[0][0],c[0][0],d[0][0]})==3
    flat = {e for p in pqrs for e in p}
    eligible = [w for w in white if flat.issubset(w)]
    assert len(eligible)==1
    w = eligible[0]
    def pair(u,v):
        i,j = sorted(map(w.index,u))
        k,l = map(w.index,v)
        return (i<k<j) != (i<l<j)
    assert not pair(c,d)
    A,B,C,D = pair(a,c),pair(a,d),pair(b,c),pair(b,d)
    assert (A and D) != (B and C)
    return 2

def analyze(selected):
    S = set(selected)
    # Use the old face permutation and undo each old turn at its arrival.
    # This yields the red-incoming port on the next selected vertex.
    sub = {}
    for a in sorted(d for d in D if d[0] in S):
        p,q = a
        while q not in S:
            p,q = face[p,q]
        sub[a] = q,p
    white = cycles(sub)
    outside = sum(all(u not in S for u,v in f) for f in ref)
    components = [{u} for u in selected]
    cyclic_words = []
    for w in white:
        word = [u for u,v in w]
        cyclic_words.append(word)
        a = set(word)
        joined = [i for i,c in enumerate(components) if a & c]
        assert joined
        merged = set().union(*(components[i] for i in joined))
        components = [c for i,c in enumerate(components) if i not in joined]
        components.append(merged)
    e = len(sub); k = len(S); q = len(white); c = len(components)
    assert e == 9*k and set().union(*components)==S
    raw = outside + e - k - q + 2*c
    # In alternating witness indices, two loops run through different reds.
    witnesses = [(wi,i,j,a,b)
                 for wi,w in enumerate(cyclic_words)
                 for i,j,a,b in combinations(range(len(w)),4)
                 if w[i] == w[a] and w[j] == w[b] and w[i] != w[j]]
    w = witnesses[0] if witnesses else None
    if raw<=56:
        lower,kind=0,'Euler'
    elif raw==58 and w:
        lower,kind=1,'ABAB'
    elif raw==58:
        assert selected in THETA
        lower,kind=theta_test(white,THETA[selected]),'Theta'
    else:
        assert raw==60 and selected in RANK
        lower,kind=rank2_test(white,RANK[selected]),'Rank4'
    cap=raw-2*lower
    return [list(selected), outside, e, k, q, c, raw, cap, kind, w]


summary = {}
all_results = []
for k in (1,2,3,4):
    data = [analyze(S) for S in combinations(range(n),k)]
    raw = Counter(r[6] for r in data)
    refined = Counter(r[7] for r in data)
    kinds = Counter(r[8] for r in data)
    assert refined == {56:len(data)}
    all_results += data
    summary[k] = [dict(sorted(raw.items())),dict(sorted(refined.items())),
                  dict(sorted(kinds.items()))]
assert len(all_results)==6195
assert summary[1]==[{56:20},{56:20},{'Euler':20}]
assert summary[2]==[{56:190},{56:190},{'Euler':190}]
assert summary[3]==[{56:1113,58:27},{56:1140},{'Euler':1113,'ABAB':27}]
assert summary[4]==[{56:4224,58:615,60:6},{56:4845},{'Euler':4224,'ABAB':593,'Theta':22,'Rank4':6}]
assert set(THETA)=={tuple(r[0]) for r in all_results if r[8]=='Theta'}
assert set(RANK)=={tuple(r[0]) for r in all_results if r[8]=='Rank4'}
j = json.dumps(all_results,separators=(',',':')) + '\n'
print('V=20 E=90 original faces=56 lengths={3:54,9:2} genus=8')
print('column sets, raw Euler bound, refined bound, certificate kinds')
for k,stats in summary.items():print(k,stats)
print('6,195 exact cut certificates sha256:',sha256(j.encode()).hexdigest())
