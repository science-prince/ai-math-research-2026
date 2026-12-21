from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path

d = Path(__file__).resolve().parent
raw = [tuple(map(int,r.split())) for r in (d/'base.txt').read_text().splitlines()]
V=set(range(45)); G=list(product(range(3),repeat=3))
X,Y = set(range(27,36)),set(range(36,45))
R=set(range(27))
def mask(P):return sum(1<<p for p in P)
def pts(x):
    assert 0<x<1<<45
    return tuple(i for i in range(45) if x>>i&1)
def coord(x,y,z):return 9*(x%3)+3*(y%3)+z%3
def act(a,b,c):
    return tuple(coord(x+a,y+b,z+c+a*y) for x,y,z in G)+tuple(27+3*((x+b)%3)+(y+c+a*x)%3 for x,y in product(range(3),repeat=2))+tuple(36+3*((x+a)%3)+(y+c-(a+x)*b)%3 for x,y in product(range(3),repeat=2))
P=tuple(act(*g) for g in G)
assert raw[0] == (899,) and len(raw)==30 and tuple(raw[3:])==P
assert len(set(P))==27 and all(set(p)==V for p in P)
base=set(raw[1]); assert len(base)==len(raw[1])==899
def orbit(x):return {mask(p[i] for i in pts(x)) for p in P}
def squares(B):
    S=set()
    for b in B:
        assert len(pts(b))==9
        for a in combinations(pts(b),6):
            m=mask(a); assert m not in S
            S.add(m)
    return S
B=squares(base)
stabilized=set()
for p in P[1:]:
    seen=set(); cycles=[]; fixed=[]
    for i in range(45):
        if i in seen: continue
        c=[i];j=p[i]
        while j!=i:c.append(j);j=p[j]
        seen.update(c)
        if len(c)==1: fixed+=c
        else: assert len(c)==3; cycles.append(mask(c))
    assert len(fixed) in (0,3)
    if fixed:cycles.append(mask(fixed))
    stabilized.update(a|b for a,b in combinations(cycles,2))
assert len(stabilized)==1347 and stabilized<=B
stars={}; regular={}
for shore in (X,Y):
    seen=set()
    for S in combinations(sorted(shore),5):
        a=mask(S)
        if a in seen:continue
        O=orbit(a);seen.update(O)
        T={b|(1<<i) for b in O for i in V-shore}
        assert len(T)==36*len(O) and len(O) in (9,27)
        (stars if len(O)==9 else regular)[min(O)]=T
stable=set.union(*stars.values())
assert len(stable)==1296 and stable<=B
anchors=sorted(regular)
assert list(raw[2])==anchors and len(anchors)==8 and all(len(t)==972 for t in regular.values())
assert len(set.union(*regular.values()))==7776
assert not set.union(*regular.values())&(stable|stabilized)
assert not B & set.union(*regular.values())
M=[tuple(map(int,r.split())) for r in (d/'ordinary.txt').read_text().splitlines()]
assert len(M)==8 and sum(map(len,M))==40
developed=set(base)
shape=[]
for i,row in enumerate(M):
    a=anchors[i]; S,T=(X,Y) if i<4 else (Y,X); c=Counter()
    for b in row:
        O=orbit(b)
        assert len(O)==27 and not developed&O and len(pts(b))==9
        assert len(set(pts(b))&S)==5 and len(set(pts(b))&T)<=2
        assert min(orbit(mask(set(pts(b))&S)))==a
        c[len(set(pts(b))&T)]+=1
        developed.update(O)
    shape.append([c[i] for i in range(3)])
U=squares(developed)
v=[len(U&regular[a]) for a in anchors]
digest=sha256(''.join(str(b)+'\n' for b in sorted(developed)).encode()).hexdigest()
assert len(developed)==1979 and len(U)==166236 and v==[972,432,648,324,216,216,972,540]
assert digest=='cb669aa4d0a518dbabf97952b5cd4284a57095c8d9fbaafeca3999e33b768680'
assert shape==[[2,5,2],[2,1,1],[2,4,0],[2,1,0],[0,2,0],[0,2,0],[0,9,0],[0,5,0]]
print('blocks:',len(developed),'unique_sixes:',len(U),'ordinary:',v,'ordinary_sum:',sum(v))
print('stabilized_sixes:',len(stabilized),'stabilized_stars:',len(stable),'shape:',shape)
print('canonical_developed_sha256:',digest)
