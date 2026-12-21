"""Exact fixed-basis verification; no optimizer or solver is used."""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import hashlib
import json
import sys
from sympy import Matrix, ZZ
from sympy.polys.matrices import DomainMatrix

N = 42
def perm(cycles):
    g=list(range(N))
    for C in cycles:
        for u,v in zip(C,C[1:]+C[:1]):g[u-1]=v-1
    assert set(g)==set(range(N))
    return tuple(g)

a=perm([(1,2,4),(3,9,7),(5,6,8),(10,11,13),(12,18,16),(14,15,17),
        (19,38,34),(20,39,36),(21,37,35),(22,42,32),(23,40,31),(24,41,33),(28,30,29)])
b=perm([(1,10),(2,11),(3,12),(4,16),(5,17),(6,18),(7,13),(8,14),(9,15),
        (19,23),(20,24),(21,22),(25,35),(26,36),(27,34),(28,33),(29,31),(30,32),
        (38,39),(41,42)])
seeds=[(1,2,3,10,11,12),(1,2,4,20,36,39),(1,2,13,17,31,34),
       (1,10,19,22,25,30),(1,11,20,21,29,34),(19,20,21,22,23,24),(19,22,31,36,38,42)]
G={tuple(range(N))}
Q=deque(G)
while Q:
    g=Q.popleft()
    for h in (a,b):
        x=tuple(h[v] for v in g)
        if x not in G:G.add(x);Q.append(x)
assert len(G)==432
D={tuple(sorted(g[i-1] for i in S)) for S in seeds for g in G}
assert len(D)==574
assert Counter(T for B in D for T in combinations(B,3))==Counter(combinations(range(N),3))

def mask(S):return sum(1<<x for x in S)
def bits(v):
    while v:
        z=v&-v;v^=z
        yield z.bit_length()-1

L={T:mask(B)^mask(T) for B in D for T in combinations(B,3)}
bad={mask(T) for B in D for T in combinations(B,4)}
items={mask(T) for T in combinations(range(N),4)}-bad

def candidates():
    found=set()
    def dive(S,U,C):
        if len(S)==7:found.add(U);return
        if len(S)+C.bit_count()<7:return
        while C:
            x=C&-C;C^=x
            if len(S)==6:found.add(U|x);continue
            i=x.bit_length()-1
            nxt=C
            for j,l in combinations(S,2):nxt &= ~L[j,l,i]
            dive(S+(i,),U|x,nxt)
    dive((),0,(1<<N)-1)
    return found

def orbits(U):
    ids={};reps=[];sizes=[]
    for x in sorted(U):
        if x in ids:continue
        k=len(reps)
        reps.append(x)
        Q=[x];ids[x]=k
        for z in Q:
            for h in (a,b):
                y=mask(h[i] for i in bits(z))
                assert y in U
                if y not in ids:ids[y]=k;Q.append(y)
                assert ids[y]==k
        sizes.append(len(Q))
    assert len(ids)==len(U)==sum(sizes)
    return ids,reps,sizes

opts=candidates()
ri,rp,rhs=orbits(items)
ci,cp,sz=orbits(opts)
assert (len(items),len(opts),len(rp),len(cp))==(103320,288504,262,708)
cols=[Counter(ri[mask(T)] for T in combinations(bits(B),4)) for B in cp]
assert all(sum(c.values())==35 for c in cols)
s=[0]*len(rp)
for C,n in zip(cols,sz):
    for i,k in C.items():s[i]+=k*n
assert all(z%r==0 for z,r in zip(s,rhs))
assert (min(z//r for z,r in zip(s,rhs)),max(z//r for z,r in zip(s,rhs)))==(74,142)

P=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("basis.json")
basis=json.loads(P.read_text())
assert len(basis)==261 and len(set(ci[x] for x in basis))==261
assert hashlib.sha256(str(basis).encode()).hexdigest()=="95d506b99af95eb6b0ef35db7a2bb2f12b98a7c390136148e91444aae325797d"
which=[ci[x] for x in basis]
B=[[cols[j][i] for j in which]+[s[i]] for i in range(len(rp))]
BT=list(map(list,zip(*B)))

def solve(A,b):
    def dm(T):return DomainMatrix.from_Matrix(Matrix(T)).convert_to(ZZ)
    V,d=dm(A).solve_den(dm([[x] for x in b]))
    d=int(d);v=[int(r[0]) for r in V.to_list()]
    if d<0:v=[-x for x in v];d=-d
    assert d>0
    assert all(sum(a*x for a,x in zip(row,v))==d*t for row,t in zip(A,b))
    return v,d

x,d=solve(B,rhs)
y,e=solve(BT,[0]*len(which)+[1])
assert all(v>0 for v in x)
assert all(sum(y[i]*k for i,k in C.items())>=0 for C in cols)
assert sum(k*v for k,v in zip(s,y))==e
t=Fraction(x[-1],d)
assert Fraction(sum(k*v for k,v in zip(rhs,y)),e)==t
assert Fraction(1,297)<t<Fraction(1,296)

# Separate full-size incidence replay of the primal (no orbit count division).
weight=[432*x[-1]]*len(cols)
for j,v in zip(which,x):
    assert (432*v)%sz[j]==0
    weight[j]+=432*v//sz[j]
acc=dict.fromkeys(items,0)
for C in opts:
    w=weight[ci[C]]
    for T in combinations(bits(C),4):acc[mask(T)]+=w
assert set(acc.values())=={432*d}
assert min(weight)==432*x[-1]

print("exact design: 574 blocks, 11480 covered triples")
print("unrestricted extension: 103320 items, 288504 options; 262 by 708 orbit quotient")
print("primal expanded on all 103320 raw rows; exact dual passes all 708 orbit columns")
print("uniform optimum:",t)
print("strictly between 1/297 and 1/296")

# A different purely local exact check: residual blocks through any fixed triple.
_,tr,tsz=orbits({mask(T) for T in combinations(range(N),3)})
assert len(tr)==36 and sum(tsz)==11480
sopts=sorted(opts)
counts=[]
for A in tr:
    rem=((1<<N)-1)^(A|L[tuple(bits(A))])
    local=[U^A for U in sopts if U&A==A]
    assert rem.bit_count()==36 and all(V&~rem==0 and V.bit_count()==4 for V in local)
    by=[0]*N
    for j,V in enumerate(local):
        for i in bits(V):by[i]|=1<<j
    blocked=[0]*len(local)
    for j,V in enumerate(local):
        for i in bits(V):blocked[j]|=by[i]
    dead=set()
    def search(R,available):
        if not R:return []
        if R in dead:return None
        best=min((by[i]&available for i in bits(R)),key=int.bit_count)
        for j in bits(best):
            ans=search(R^local[j],available&~blocked[j])
            if ans is not None:return [local[j]]+ans
        dead.add(R)
        return None
    W=search(rem,(1<<len(local))-1)
    assert W is not None and Counter(i for V in W for i in bits(V))==Counter(bits(rem))
    assert len(W)==9 and all((V|A) in opts for V in W)
    counts.append(len(local))
assert (min(counts),max(counts))==(822,1134)
print("36 triple-orbit exact partitions checked; 9 blocks each, 822--1134 local options")
