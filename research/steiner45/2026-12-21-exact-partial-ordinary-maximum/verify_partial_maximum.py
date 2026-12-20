"""Independent exact saturation replay for seven literal order-27 Steiner packings.
Usage: python3 verify_saturation.py PATH_TO_R37_BUNDLE PATH_TO_R38_BUNDLE
Prior files are SHA-pinned and parsed for literals only, never executed.
"""
import ast
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import sys

def parse(path, digest):
    raw=path.read_bytes()
    assert sha256(raw).hexdigest()==digest
    return {s.targets[0].id:s.value for s in ast.parse(raw).body
            if isinstance(s,ast.Assign) and len(s.targets)==1 and isinstance(s.targets[0],ast.Name)}

r37,r38=map(Path,sys.argv[1:])
K=parse(r37/"verify.py","6488e7e2876092eed195aa525065b2a62a3a3d720cdd11712425111c5641d23c")
L=parse(r37/"verify_lifts.py","8e023a4c7ded1844a6a5f2274120d4c553f3bd73b64bc49b911b24d7c1224b89")
M=parse(r38/"witnesses.py","0092a606b058d0aec3b4e7842b0cd80691569b2a1ebdedb9c0b4c33107100648")
ids,rows,pool=(ast.literal_eval(K[k]) for k in ("IDs","rows","pool"))
redesign,dirs=(ast.literal_eval(L[k]) for k in ("A","D"))
alternate=ast.literal_eval(M["ALTERNATE"])
F=list(product(range(3),repeat=3))
ind={g:i for i,g in enumerate(F)}
X=tuple(range(27,36));Y=tuple(range(36,45))
V=set(range(45))
def mul(g,h):
    a,b,c=g;u,v,w=h
    return ((a+u)%3,(b+v)%3,(c+w+a*v)%3)
def action(g):
    a,b,c=g
    return tuple(ind[mul(g,h)] for h in F)+tuple(
        27+3*((u+b)%3)+(v+c+a*u)%3 for u,v in product(range(3),repeat=2)
    )+tuple(36+3*((u+a)%3)+(v+c-(a+u)*b)%3 for u,v in product(range(3),repeat=2))
G=list(map(action,F))
assert len(set(G))==27 and all(tuple(p[k] for k in q)==action(mul(g,h)) for g,p in zip(F,G) for h,q in zip(F,G))
def mask(S):return sum(1<<i for i in S)
def pts(b):
    while b:
        s=b&-b
        yield s.bit_length()-1
        b-=s
def orbit(b):
    pp=tuple(pts(b))
    return {mask(g[i] for i in pp) for g in G}
def develop(L):return {b for a in L for b in orbit(a)}
def central(dx,dy):
    H={(0,u,v):mask(ind[u,v,k] for k in range(3)) for u,v in product(range(3),repeat=2)}
    H.update({(s,u):mask(18+9*s+3*u+v for v in range(3)) for s in (1,2) for u in range(3)})
    triples=[[(s,u) for u in range(3)] for s in (1,2)]
    for u,v in product(range(3),repeat=2):
        triples.append([(1,v),(2,u),(0,u,v)])
        for j,(a,b) in enumerate((dx,dy),1):
            w,z=(u+a)%3,(v+b)%3
            t=-(v+z)%3 if j==1 else -(u+w)%3
            triples.append([(j,t),(0,u,v),(0,w,z)])
    for a,b in set(dirs)-{dx,dy}:
        triples.extend({tuple(sorted((0,(u+t*a)%3,(v+t*b)%3) for t in range(3)))
                        for u,v in product(range(3),repeat=2)})
    out={sum(H[k] for k in t) for t in triples}
    assert len(out)==35 and develop(out)==out
    return out

targets={}
for side in (X,Y):
    orbs={min(o):o for s in combinations(side,5) if len(o:=orbit(mask(s)))==27}
    assert len(orbs)==4 and sum(map(len,orbs.values()))==108
    for rep,o in orbs.items():
        targets[rep]={a|(1<<x) for a in o for x in V-set(side)}
        assert len(targets[rep])==972
assert sorted(targets)==[10603200512,12213813248,12482248704,12616466432,
                         5428838662144,6253472382976,6390911336448,6459630813184]

def audit(A,base):
    # If an old block meets A in k points, any (6-k)-set of its exterior
    # forbids all candidate exterior four-sets containing it. This uses no
    # old program's candidate lists or compatibility matrix.
    E=sorted(V-set(X if A<(1<<36) else Y))
    ext=mask(E)
    forbidden=[set() for _ in range(5)]
    for b in base:
        k=(b&A).bit_count()
        if k>=2 and (b&ext).bit_count()>=6-k:
            assert k<=5
            forbidden[6-k].update(mask(c) for c in combinations(pts(b&ext),6-k))
    C=[]
    for T in combinations(E,4):
        if any(any(mask(c) in forbidden[k] for c in combinations(T,k)) for k in range(1,5)):
            continue
        t=mask(T);b=A|t;o=orbit(b)
        if len(o)==27 and all((b&a).bit_count()<=5 for a in o-{b}):
            C.append((t,b,o))
    count=[sum(bool(t>>u&1) for t,_,_ in C) for u in E]
    nodes=0
    def dfs(active,remaining):
        nonlocal nodes
        nodes+=1
        if not remaining:return True
        # First minimum-incidence outside point in natural point ordering.
        per=[[c for c in active if c[0]>>u&1] for u in pts(remaining)]
        owners=min(per,key=len)
        for t,b,_ in owners:
            nextA=[(s,z,o) for s,z,o in active if not s&t and all((b&a).bit_count()<=5 for a in o)]
            if dfs(nextA,remaining^t):return True
        return False
    assert not dfs(C,ext)
    adj=[0]*len(C)
    for j,(s,z,o) in enumerate(C):
        for i,(t,b,_) in enumerate(C[:j]):
            if not s&t and all((b&a).bit_count()<=5 for a in o):
                adj[j]|=1<<i
                adj[i]|=1<<j
    count_by_size=[0]*10
    best=[]
    def expand(P,L):
        nonlocal best
        count_by_size[len(L)]+=1
        if len(L)>len(best):best=L
        while P:
            b=P&-P;i=b.bit_length()-1;P-=b
            expand(P&adj[i],L+[i])
    expand((1<<len(C))-1,[])
    assert len(best)<=7
    if len(best)==7:
        reps=[C[i][1] for i in best]
        greater=base|develop(reps)
        assert len(greater)==1574
        L=set()
        for z in greater:
            S={mask(T) for T in combinations(pts(z),6)}
            assert len(S)==84 and not S&L
            L.update(S)
        assert len(L)==132216 and len(L&targets[A])==756
        print("SEVEN",A,reps,"covered",len(L&targets[A]),"unique",len(L),"cliques",count_by_size,flush=True)
    return (len(C),min(count),max(count),nodes,len(best),sum(count_by_size))

res={}
for (i,j),row in zip(ids,rows):
    label=f"{i}{j}"
    six,stable=redesign[i,j]
    a,b,last=alternate[label]
    base=central(dirs[i],dirs[j])|develop([pool[k] for k in row]+six+stable+last)
    assert len(base)==1385 and develop(base)==base and len(develop(six))==162
    used=set()
    for block in base:
        assert block.bit_count()==9
        s={mask(T) for T in combinations(pts(block),6)}
        assert len(s)==84 and not (s&used)
        used.update(s)
    assert len(used)==116340
    covered={min(orbit(a)),min(orbit(b))}
    assert len(covered)==2 and all(targets[k]<=used for k in covered)
    assert all(not (v&used) for k,v in targets.items() if k not in covered)
    table=[(c,*audit(c,base)) for c in sorted(set(targets)-covered)]
    assert len(table)==6 and all(r[4]<=5 for r in table)
    res[label]=table
    print(label,"already complete",*sorted(covered),"remaining (anchor,candidates,min,max,nodes,maxClique,nCliq)",table,flush=True)
assert len(res)==7
print("cases",sum(map(len,res.values())),"DFS nodes",sum(r[4] for table in res.values() for r in table),
      "empty pivots",sum(r[2]==0 for table in res.values() for r in table))
