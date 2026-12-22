
from collections import Counter, deque
from itertools import combinations
import hashlib, json, sys
def verify(C):
    n,s=C["n"],C["step"]
    V=list(combinations(range(n),2))
    ind={e:i for i,e in enumerate(V)}
    # Independent Johnson adjacency rather than a remembered output of search.
    NB=[sorted(i for i,b in enumerate(V) if i!=j and (a[0] in b or a[1] in b))
        for j,a in enumerate(V)]
    N=len(V); d=2*(n-2)
    assert len(ind)==n*(n-1)//2 and all(len(x)==d for x in NB)
    q=C.get("moving",n)
    trans=[ind[tuple(sorted(((a+s)%q if a<q else a,(b+s)%q if b<q else b)))] for a,b in V]
    assert set(trans)==set(range(N))
    rot=[None]*N
    for v,row in C["reps"]:
        origin=v
        pts=NB[v]
        while True:
            assert rot[v] is None
            assert all(0<=x<N for x in row)
            rot[v]=dict(zip(pts,row))
            v=trans[v]
            if v==origin: break
            pts=[trans[x] for x in pts]
            row=[trans[x] for x in row]
    assert all(row is not None for row in rot)
    # No representative-only shortcut here. Traverse every actual vertex link.
    for v,row in enumerate(rot):
        assert set(row)==set(NB[v])==set(row.values())
        start=NB[v][0]; x=start; seen=set()
        while x not in seen:
            seen.add(x); x=row[x]
        assert x==start and seen==set(NB[v])
    seen={0}; Q=deque([0])
    while Q:
        v=Q.popleft()
        for w in NB[v]:
            if w not in seen:
                seen.add(w); Q.append(w)
    assert seen==set(range(N))
    # Initialize directed edges from actual graph, not witness.
    dart={(u,v) for u in range(N) for v in NB[u]}
    assert all((v,u) in dart for u,v in dart)
    all_darts=len(dart)
    target=set(dart); lens=Counter(); h=[]; all_faces=[]
    while target:
        a=min(target); c=a; fc=[]
        while c in target:
            target.remove(c); fc.append(c[0]); u,v=c; c=(v,rot[v][u])
        assert c==a
        all_faces.append(fc)
        lens[len(fc)]+=1
        if len(fc)!=3:
            k=fc.index(min(fc)); h.append(fc[k:]+fc[:k])
    assert sorted(h)==sorted(C["hex"])
    E=all_darts//2; F=sum(lens.values()); chi=N-E+F
    assert all_darts==N*d==sum(k*v for k,v in lens.items())
    assert 2-chi>0 and (2-chi)%2==0 and min(lens)>=3
    lower=(6-3*N+E+5)//6
    g=(2-chi)//2
    assert lower==g
    frozen=json.dumps([[rot[v][u] for u in row] for v,row in enumerate(NB)],separators=(',',':')).encode()
    print(f"n={n}, links={N} of length {d}, darts={all_darts}, edges={E}, faces={dict(sorted(lens.items()))}, chi={chi}, genus={g} matches Euler lower, rotation SHA-256={hashlib.sha256(frozen).hexdigest()}")
    return all_faces

if __name__=="__main__":
    with open(sys.argv[1] if len(sys.argv)>1 else "certificates.json",encoding="utf-8") as f:
        certificates=json.load(f)
    with open(sys.argv[2] if len(sys.argv)>2 else "faces.json",encoding="utf-8") as f:
        known=json.load(f)
    assert len(known)==len(certificates)
    for C,E in zip(certificates,known):
        assert C["n"]==E["n"] and verify(C)==E["faces"]
