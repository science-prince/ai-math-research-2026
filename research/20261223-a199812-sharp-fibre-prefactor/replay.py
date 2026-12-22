"""Exact independent enumeration and arithmetic fixtures. No asymptotic is tested by enumeration."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb

N = 13
Z = (0,)*(N+1)
I = (1,) + Z[:-1]
X = (0,) + I[:-1]
def plus(a,b): return tuple(x+y for x,y in zip(a,b))
def minus(a,b): return tuple(x-y for x,y in zip(a,b))
def shift(a): return (0,) + a[:-1]
def mul(a,b):
    r = [0]*(N+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:N+1-i]):
                if y: r[i+j] += x*y
    return tuple(r)
def inv1(a):
    assert a[0] == 0 and min(a) >= 0
    support = [(i,v) for i,v in enumerate(a) if v]
    b = [1]
    for i in range(1,N+1):
        b.append(sum(v*b[i-j] for j,v in support if j<=i))
    return tuple(b)

@lru_cache(None)
def size_height(v): return 1+max(map(size_height,v),default=0)
# Binary-tree split and explicit ordinal addition, not the left-spine derivation.
A = [Counter(), Counter({():1})]
njoins = 0
for n in range(2,N+1):
    c = Counter()
    for k in range(1,n):
        for l,ml in A[k].items():
            for r,mr in A[n-k].items():
                keep = len(l)
                while keep and l[keep-1] < r: keep -= 1
                c[l[:keep]+(r,)] += ml*mr
                njoins += 1
    assert sum(c.values()) == comb(2*n-2,n-1)//n
    A.append(c)

V = sorted(set().union(*A))
E = {v:tuple(c[v] for c in A) for v in V}
H = {}
B = [Z]*(N+1)
prefix = Z
for v in V:
    H[v] = prefix
    prefix = plus(prefix,E[v])
    j = size_height(v)
    B[j] = plus(B[j],E[v])
for j in range(1,N+1):
    B[j] = plus(B[j], B[j-1])
    assert B[j] == shift(inv1(B[j-1]))
Q = [I,I]
W = [I,I]
for j in range(2,N+1):
    Q.append(minus(Q[-1],shift(Q[-2])))
    W.append(mul(W[-1],inv1(B[j-1])))
    assert mul(Q[-1],W[-1]) == I

@lru_cache(None)
def parts(a):
    j = size_height(a)
    R = minus(H[a],B[j-1])
    assert min(R) >= 0
    return inv1(mul(R,inv1(B[j-1])))

checked = 0
for v in V:
    h = size_height(v)
    g = I
    t = v
    while t:
        a = t[0]
        suffix = t[1:]
        g = mul(g,mul(E[suffix][1:]+(0,),parts(a)))
        t = a
    assert min(g) >= 0
    # Two extractions: positive product, and division by the pure tower.
    assert (0,)*h+mul(W[h-1],g)[:N+1-h] == E[v]
    assert mul(Q[h-1],E[v])[h:] == g[:N+1-h]
    checked += 2*(N+1-h)
print("Literal binary joins; represented Catalan bracketings:",njoins,sum(map(lambda c:sum(c.values()),A)))
print("Distinct ordinal labels; exact prefactor coefficient comparisons:",len(V),checked)

def bx(x,h):
    b = [F(0)]
    for _ in range(h):
        if b[-1] >= 1: return None
        b.append(x/(1-b[-1]))
    return b

def lo_crit(h):
    l,u = F(1,4),F(1)
    for _ in range(22):
        m = (l+u)/2
        b = bx(m,h-1)
        if b is not None and b[-1] <= 1: l=m
        else: u=m
    return l

def exact_pair_function(x):
    @lru_cache(None)
    def exact(v):
        p,lt = F(1),F(0)
        for a in v:
            e,h = exact(a)
            lt += p/(1-h)
            p *= e/(1-h)
        return x*p,x*lt
    return exact

tilt = defects = 0
for h in range(2,N+1):
    r = lo_crit(h)
    bs = bx(r,h-1)
    assert bs is not None and bs[-1]<=1
    gf = exact_pair_function(r)
    q0,q1 = F(1),F(1)
    for _ in range(2,h): q0,q1=q1,q1-r*q0
    # Pure tower at the same exact rational subcritical point.
    tower = r**h/q1
    for v in V:
        if size_height(v)!=h: continue
        e,_ = gf(v)
        assert 0 < e<=tower
        tilt += 1
        while len(v)==1: v=v[0]
        j=size_height(v)
        if not v or j==h: continue
        s=v[1:]
        e,a=gf(s)
        bound=max(r/bs[j-1],r*bs[j]/(bs[j]-r))
        assert (e/(bs[j]-a))/(r/bs[j]) <= bound
        defects += 1
print("Exact critical-subpoint mass and non-unary hazard comparisons:",tilt,defects)

X0=F(1,4)
gf0=exact_pair_function(X0)
B0=bx(X0,N)
seedcases=0
for v in (u for i,u in enumerate(V) if i%137==0):
    d=size_height(v)
    e,a=gf0(v)
    assert B0[d-1]<=a<B0[d]
    D=d-2*(d+1)*a
    assert 0<D<=1-2*a
    P0,P1=F(1),1-a
    b,p=a,e
    for i in range(1,26):
        p*=X0/(1-b)
        b=X0/(1-b)
        assert p==e*X0**i/P1
        P0,P1=P1,P1-X0*P0
        seedcases+=1
for k in range(1,65):
    e,a=gf0(((),)*k)
    assert (2-6*a)/(1-2*a)==F(6,4**k+2)
print("Exact bounded-germ seeded-continuant comparisons and closed-form widths:",seedcases,64)

# An independent four-factor rational example checks the coefficient envelope.
capcases=0
for zs in ((F(2,3),F(1,3),F(1,6)),(F(9,10),F(3,5),F(1,4),F(1,8)),
           (F(5,7),F(4,7)),(F(2,5),)):
    c=list(I)
    u=F(1)
    for i,p in enumerate(zs):
        if i: u/=1-p/zs[0]
        c=[sum(c[j]*p**(k-j) for j in range(k+1)) for k in range(N+1)]
    for m,y in enumerate(c):
        assert y <= u*zs[0]**m
        capcases+=1
print("Exact positive-pole coefficient-envelope comparisons:",capcases)
print("All exact checks passed.")
