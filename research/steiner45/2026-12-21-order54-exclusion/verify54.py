from itertools import product,combinations
from collections import Counter
F=list(product(range(3),repeat=3))
e=(0,0,0)
h=(0,0,1)
x=(1,0,0)
y=(0,1,0)
def mul(g,u):
 a,b,c=g; d,k,j=u
 return ((a+d)%3,(b+k)%3,(c+j+a*k)%3)
def phi(g):
 a,b,c=g
 return b,a,(a*b-c)%3
def lcoset(g,s):return tuple(sorted([g,mul(g,s),mul(g,mul(s,s))]))
O=[sorted({lcoset(g,s) for g in F}) for s in [x,y]]
V=[(0,g) for g in F]+[(j+1,C) for j,cl in enumerate(O) for C in cl]
def move(g,P,t):
 k,v=P
 if t:
  if not k:v=phi(v)
  else:k=3-k;v=tuple(sorted(map(phi,v)))
 if not k:return (k,mul(g,v))
 return (k,tuple(sorted(mul(g,u) for u in v)))

# Standalone exact certificate for the canonical order-54 action.
from math import comb
perms=[tuple(V.index(move(g,P,t)) for P in V) for g,t in product(F,range(2))]
assert len(V)==45 and len(set(perms))==54
def compose(p,q):return tuple(p[j] for j in q)
assert {compose(p,q) for p in perms for q in perms}==set(perms)
def cycles(p):
    unseen=set(range(len(p))); out=[]
    while unseen:
        a=min(unseen);v=a;c=[]
        while v in unseen:
            unseen.remove(v);c.append(v);v=p[v]
        assert v==a;out.append(tuple(sorted(c)))
    return sorted(out)
def mask(S):return sum(1<<i for i in S)
def points(S):return tuple(i for i in range(45) if S>>i&1)
def develop(p,S):return mask(p[i] for i in points(S))
cycle_profile=Counter(tuple(sorted(map(len,cycles(p)))) for p in perms)
assert cycle_profile=={
    (1,)*45:1,(1,)*3+(2,)*21:9,(1,)*3+(3,)*14:12,(3,)*15:14,(3,)+(6,)*7:18}
forced6={}
for p,(g,t) in zip(perms,product(F,range(2))):
    cs=cycles(p)
    if max(map(len,cs))!=6:continue
    assert Counter(map(len,cs))=={3:1,6:7}
    A=mask(next(c for c in cs if len(c)==3))
    for c in cs:
        if len(c)==6:forced6[A|mask(c)]=(g,t)
hp=perms[2*F.index(h)]
C=cycles(hp); assert len(C)==15 and all(len(c)==3 for c in C)
def coord(v):
    k,p=v
    if not k:return(k,p[0],p[1])
    if k==1:return(k,p[0][1])
    return(k,p[0][0])
idx={coord(V[c[0]]):i for i,c in enumerate(C)}
assert len(idx)==15 and all(coord(V[u])==coord(V[c[0]]) for c in C for u in c)
st0=[[(1,j) for j in range(3)],[(2,j) for j in range(3)]]
for a,b in product(range(3),repeat=2):
    st0.append([(1,b),(2,a),(0,a,b)])
    st0.append([(1,b),(0,a,(b+1)%3),(0,a,(b-1)%3)])
    st0.append([(2,a),(0,(a+1)%3,b),(0,(a-1)%3,b)])
for d,k in product([1,2],range(3)):
    st0.append([(0,a,(d*a+k)%3) for a in range(3)])
ST=sorted(tuple(sorted(idx[u] for u in T)) for T in st0)
assert len(ST)==35 and Counter(E for T in ST for E in combinations(T,2))=={E:1 for E in combinations(range(15),2)}
forcedh={mask(p for u in T for p in C[u]) for T in ST}
mandatory=set(forced6)|forcedh
assert (len(forced6),len(forcedh),len(mandatory))==(57,35,89)
assert all(B.bit_count()==9 for B in mandatory)
assert all((A&B).bit_count()<=5 for A,B in combinations(mandatory,2))
assert all({develop(p,S) for S in mandatory}==mandatory for p in perms)
g=(1,1,0); q=perms[2*F.index(g)]
Q=cycles(q); assert len(Q)==15 and all(len(c)==3 for c in Q)
U0=V.index((0,e));X0=V.index((1,lcoset(e,x)))
A=mask(next(c for c in Q if U0 in c))
B=mask(next(c for c in Q if X0 in c))
T=A|B
assert points(T)==(0,12,25,27,30,34)
assert all((T&M).bit_count()<6 for M in mandatory)
rest=[c for c in Q if mask(c)&T==0]
assert len(rest)==13
print("Order 54: cycle profiles",sorted((len(s),k) for s,k in cycle_profile.items()))
print("Mandatory blocks: central",len(forcedh),"order-six",len(forced6),"union",len(mandatory))
print("Forced invariant six-set:",points(T))
# Literal independently checked table: each candidate conflicts with the
# displayed mandatory block; the two sets of blocks were derived above.
bad=[117469191,117469191,38081801,36311697,43030625,43030625,36311697,
     38081801,68585259008,68585259008,6684181267712,9501677716096,18984971798592]
assert [points(mask(c)) for c in rest]==[
    (1,13,26),(2,14,24),(3,16,18),(4,17,19),(5,15,20),(6,11,23),
    (7,9,21),(8,10,22),(28,31,35),(29,32,33),(36,41,42),(37,39,43),(38,40,44)]
for c,D in zip(rest,bad):
    S=T|mask(c)
    assert S.bit_count()==9 and develop(q,S)==S
    assert D!=S and D in mandatory and (D&S).bit_count()>=6
    print(c, D, (D&S).bit_count(), "central" if D in forcedh else "order-6")
print("All 13 candidate extensions excluded.")
