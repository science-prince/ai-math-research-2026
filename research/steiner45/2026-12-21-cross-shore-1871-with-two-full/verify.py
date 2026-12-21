"""Independent literal orbit and incidence audit; does not run any search."""
from collections import Counter
from itertools import combinations, product
import json
import sys
from pathlib import Path

entries=json.loads((Path(__file__).resolve().parent/'witnesses.json').read_text())
triples=list(product(range(3),repeat=3))
V=set(range(45)); R=set(range(27)); X=set(range(27,36)); Y=set(range(36,45))
directions=((1,0),(0,1),(1,1),(1,2))

def coords(x,y,z):return 9*(x%3)+3*(y%3)+(z%3)
def perm(g):
    a,b,c=g
    return tuple(coords(x+a,y+b,z+c+a*y) for x,y,z in triples)+tuple(
        27+3*((x+b)%3)+(y+c+a*x)%3 for x,y in product(range(3),repeat=2))+tuple(
        36+3*((x+a)%3)+(y+c-(a+x)*b)%3 for x,y in product(range(3),repeat=2))
def groupmult(g,h):
    a,b,c=g;x,y,z=h
    return (a+x)%3,(b+y)%3,(c+z+a*y)%3
G=tuple(perm(g) for g in triples)
assert G[0]==tuple(range(45)) and len(set(G))==27
assert all(set(p)==V and set(p[i] for i in X)==X and set(p[i] for i in Y)==Y for p in G)
assert all(tuple(p[q[i]] for i in range(45))==perm(groupmult(g,h))
           for g,p in zip(triples,G) for h,q in zip(triples,G))

def mask(S):return sum(1<<i for i in S)
def points(b):
    assert 0<=b<1<<45
    return tuple(i for i in range(45) if b>>i&1)
def orbit(b):
    q=points(b)
    return {mask(p[i] for i in q) for p in G}
def lift(reps):return {b for r in reps for b in orbit(r)}
def cycles(p):
    Q=set(range(45))
    while Q:
        i=min(Q); j=i; U=[]
        while j in Q:
            Q.remove(j);U.append(j);j=p[j]
        assert j==i
        yield U

def central(dx,dy):
    H={(0,u,v):mask(coords(u,v,w) for w in range(3)) for u,v in product(range(3),repeat=2)}
    H.update({(s,u):mask(18+9*s+3*u+v for v in range(3)) for s in (1,2) for u in range(3)})
    ix=[[(s,u) for u in range(3)] for s in (1,2)]
    for u,v in product(range(3),repeat=2):
        ix.append([(0,u,v),(1,v),(2,u)])
        for j,(a,b) in enumerate((dx,dy),1):
            w,z=(u+a)%3,(v+b)%3
            t=(-(v+z) if j==1 else -(u+w))%3
            ix.append([(j,t),(0,u,v),(0,w,z)])
    for a,b in directions:
        if (a,b) not in {dx,dy}:
            ix+=list({tuple(sorted((0,(u+a*k)%3,(v+b*k)%3) for k in range(3)))
                       for u,v in product(range(3),repeat=2)})
    out={sum(H[k] for k in I) for I in ix}
    assert len(out)==35
    return out

def covered(B):
    ans=set()
    for b in B:
        q=points(b)
        assert len(q)==9
        s={mask(z) for z in combinations(q,6)}
        assert len(s)==84 and not (s&ans)
        ans.update(s)
    return ans

# Every nonidentity element has only fixed points and 3-cycles. Hence a
# stabilized six-set is the union of two nontrivial cycles, or one such
# cycle and all three fixed points.
NF=set()
for p in G[1:]:
    cyc=list(cycles(p))
    assert {len(c) for c in cyc}<={1,3}
    F=[a[0] for a in cyc if len(a)==1]
    assert len(F) in [0,3]
    threes=[mask(a) for a in cyc if len(a)==3]+([mask(F)] if F else [])
    NF.update(a|b for a,b in combinations(threes,2))
assert len(NF)==1347
ST=set(); OR={}
for S in (X,Y):
    seen=set()
    for pts in combinations(sorted(S),5):
        a=mask(pts)
        if a in seen:continue
        o=orbit(a);seen.update(o)
        stars={b|(1<<j) for b in o for j in V-S}
        assert len(stars)==36*len(o) and len(o) in (9,27)
        if len(o)==9: ST.update(stars)
        else: OR[min(o)]=stars
assert len(ST)==1296 and len(OR)==8 and not(NF&ST)
assert all(len(v)==972 for v in OR.values()) and len(set.union(*OR.values()))==7776
assert not set.union(*OR.values())&(NF|ST)
anchors=sorted(OR)
assert anchors==[10603200512,12213813248,12482248704,12616466432,
                 5428838662144,6253472382976,6390911336448,6459630813184]

def check(key,row):
    base0=central(*map(tuple,row['xy_directions']))|lift(row['mandatory_reps'])
    drep=row['double_duty_reps']; srep=row['stabilized_reps']; orep=row['ordinary_reps']
    D,S,O=map(lift,(drep,srep,orep))
    assert len(base0)==413 and len(D)==27*len(drep)==162 and len(S)==27*len(srep)==324
    assert all(tuple(len(set(points(b))&Q) for Q in (R,X,Y))==(1,4,4) for b in D)
    assert all(len(orbit(r))==27 for r in drep+srep+orep)
    B=base0|D|S
    assert len(B)==899
    base_c=covered(B)
    assert len(base_c)==75516 and NF|ST<=base_c and not base_c&set.union(*OR.values())
    assert len(O)==27*len(orep) and len(B|O)==899+len(O)
    assert all(tuple(len(set(points(b))&Q) for Q in (R,X,Y)) in {(3,5,1),(3,1,5)} for b in O)
    full=B|O
    assert lift(full)==full
    inc=covered(full)
    assert len(inc)==84*len(full) and NF|ST<=inc
    reps=Counter()
    for b in orep:
        U=set(points(b));side=X if len(X&U)==5 else Y
        assert len(side&U)==5
        A=mask(side&U)
        assert len(orbit(A))==27 and A==min(orbit(A)) and A in OR
        reps[A]+=1
    counts={k:len(inc&OR[k]) for k in anchors}
    assert all(counts[k]==108*reps[k] for k in anchors)
    for layer in (drep,srep,orep):
        before=len(lift(layer))
        assert before==27*len(layer)
    summary=[counts[k] for k in anchors]
    print(key,f"blocks {len(full)} sixes {len(inc)} double-duty {len(drep)} orbits / {len(D)} blocks",
          f"stabilized {len(srep)} orbits / {len(S)} blocks; required nonfree {len(NF)} stabilized {len(ST)}",
          f"ordinary {summary} total {sum(summary)} full {summary.count(972)}")
    return len(full),len(inc),summary

expected={
 '12':(1871,157164,[324,972,324,324,324,324,972,324]),
 '20':(1871,157164,[216,972,324,324,324,972,324,432])}
assert set(entries)==set(expected)
if len(sys.argv)==3 and sys.argv[1]=='--emit':
    r=entries[sys.argv[2]]
    B=central(*map(tuple,r['xy_directions']))|lift(r['mandatory_reps']+r['double_duty_reps']+r['stabilized_reps'])
    assert len(B)==899
    print(len(B))
    print(*sorted(B))
    print(*anchors)
    for p in G: print(*p)
    sys.exit(0)
assert len(sys.argv)==1
for key,row in entries.items():assert check(key,row)==expected[key]
