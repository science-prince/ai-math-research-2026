"""Independent literal orbit and incidence audit; does not run any search."""
from collections import Counter
from itertools import combinations, product
import json
import sys
from hashlib import sha256
from pathlib import Path

M=json.loads((Path(__file__).resolve().parent/'witness.json').read_text())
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


z=M['base']
core=central(*map(tuple,z['directions']))|lift(z['mandatory_reps'])
assert len(core)==413 and lift(core)==core
OLD4=lift(z['double_duty_old'])
OLD5=lift(z['stabilized_old'])
assert len(OLD4)==162 and len(OLD5)==324 and len(OLD4|OLD5|core)==899
Sx={a|(1<<k) for v in combinations(sorted(X),5) if len(orbit(a:=mask(v)))==9 for k in V-X}
Sy={a|(1<<k) for v in combinations(sorted(Y),5) if len(orbit(a:=mask(v)))==9 for k in V-Y}
Xm=mask(X);Ym=mask(Y)
yst={b for b in OLD5 if (b&Ym).bit_count()==5}
assert len(yst)==162 and len(Sx)==len(Sy)==648 and Sx|Sy==ST
assert Sx|Sy|NF <= covered(core|OLD5|OLD4)

rr,cv=M['triple']
assert all(m & (Xm if f<4 else Ym)==anchors[f] for f,m in rr)
assert all((m&Xm).bit_count()==1 for f,m in rr if f==6)
P=lift(m for f,m in rr)
assert len(P)==27*len(rr) and not(P & (core|yst))
B=core|yst|P
C=covered(B)
assert len(B)==1304 and len(C)==109536
assert Sy|NF <= C and not (Sx&C)
assert [len(C&OR[a]) for a in anchors]==cv
print('triple',len(B),'distinct sixes',len(C),'ordinary',cv,
      'nonfree',len(C&NF),'X,Y stabilized',[len(C&Sx),len(C&Sy)])
print('triple developed sorted mask digest',sha256(''.join(f'{m}\n' for m in sorted(B)).encode()).hexdigest())
if len(sys.argv)>1 and sys.argv[1]=='--emit-stable':
    h=[min(o) for v in combinations(sorted(X),5) if len(o:=orbit(mask(v)))==9]
    print(len(B));print(*sorted(B));print(*sorted(set(h)))
    for g in G:print(*g)

R5=lift(M['restore_five'])
assert len(R5)==135 and not (R5&B)
B5=B|R5
C5=covered(B5)
assert len(B5)==1439 and len(C5)==120876
assert Sy|NF <= C5 and len(C5&Sx)==540
assert [len(C5&OR[a]) for a in anchors]==cv
print('restore five',len(B5),'distinct sixes',len(C5),'ordinary',cv,
      'nonfree',len(C5&NF),'X,Y stabilized',[len(C5&Sx),len(C5&Sy)])
print('restore-five developed sorted mask digest',sha256(''.join(f'{m}\n' for m in sorted(B5)).encode()).hexdigest())
