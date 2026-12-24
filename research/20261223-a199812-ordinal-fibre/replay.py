"""Exact independent replay for ordinal multiplicity, not a kernel proof."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb

N = 13
ZERO = (0,) * (N+1)
ONE = (1,) + (0,) * N
Z = (0,1) + (0,) * (N-1)

def add(x,y): return tuple(a+b for a,b in zip(x,y))
def mul(x,y):
    r = [0]*(N+1)
    for i,a in enumerate(x):
        if a:
            for j in range(N+1-i):
                if y[j]:
                    r[i+j] += a*y[j]
    return tuple(r)
def shift(x): return (0,)+x[:-1]
def reciprocal(h):
    assert not h[0]
    r = [1]
    for i in range(1,N+1):
        r.append(sum(h[j]*r[i-j] for j in range(1,i+1)))
    return tuple(r)

# All bracketings over distinct tree nodes, without shape aggregation.
@lru_cache(None)
def trees(n):
    if n == 1: return ((),)
    return tuple((a,b) for i in range(1,n)
                 for a in trees(i) for b in trees(n-i))

# Literal recursive Cantor addition (delete left suffix before adding).
@lru_cache(None)
def value(t):
    if not t: return ()
    a,b = map(value,t)
    k = len(a)
    while k and a[k-1] < b: k -= 1
    return a[:k]+(b,)

@lru_cache(None)
def height(v): return 1+max(map(height,v),default=0)
@lru_cache(None)
def size(v): return 1+sum(map(size,v))

# Left-spine enumeration plus raw suffix-max check, not the value recursion.
@lru_cache(None)
def spine(t):
    out = []
    while t:
        t,b=t
        out.append(b)
    return tuple(reversed(out))

def split_marks(word):
    jmax = None
    positions = []
    for i in range(len(word)-1,-1,-1):
        if jmax is None or word[i]>=jmax:
            positions.append(i)
            jmax = word[i]
    positions.reverse()
    w = []
    last = 0
    for j in positions:
        x = word[j]
        assert all(a < x for a in word[last:j])
        w.extend(word[last:j])
        w.append(x)
        last = j+1
    assert tuple(w) == word and last == len(word)
    return tuple(word[j] for j in positions)

counts = [Counter()]
hc = [Counter()]
tot = 0
for n in range(1,N+1):
    c = Counter()
    h = Counter()
    for t in trees(n):
        w = tuple(value(x) for x in spine(t))
        v = value(t)
        assert split_marks(w) == v
        hv = height(v)
        assert hv == 1+max(map(height,w),default=0)
        assert size(v) <= n
        c[v]+=1
        h[hv]+=1
    assert sum(c.values()) == comb(2*n-2,n-1)//n
    counts.append(c)
    hc.append(h)
    tot += sum(c.values())

@lru_cache(None)
def gf(v):
    p = ONE; h = ZERO
    for a in v:
        aeq,alt = gf(a)
        s = reciprocal(alt)
        h = add(h, mul(p,s))
        p = mul(p,mul(aeq,s))
    return shift(p),shift(h)

@lru_cache(None)
def dyadic(v):
    p = Fraction(1); h = Fraction(0)
    for a in v:
        eq,lt = dyadic(a)
        assert 0 <= lt < Fraction(1,2)
        s = 1/(1-lt)
        h += p*s
        p *= eq*s
    return p/4,h/4

V = sorted(set().union(*counts))
prefix = ZERO
br = 0
for v in V:
    eq,lt = gf(v)
    assert lt == prefix
    assert eq == tuple(c[v] for c in counts)
    eq1,lt1 = dyadic(v)
    assert 0 < eq1 <= Fraction(1,2**(size(v)+1))
    assert 0 <= lt1 < Fraction(1,2)
    prefix = add(prefix,eq)
    br += 2*(N+1)
assert prefix == tuple(sum(c.values()) for c in counts)
print("All binary bracketings and left-spine reconstructions:",tot)
print("Distinct canonical shapes ever seen:",len(V))
print("Exact equality/sublevel coefficient comparisons:",br)
print("Exact dyadic size/threshold bounds:",2*len(V))
print("Range counts:",",".join(str(len(c)) for c in counts[1:]))
print("Largest preimages:",",".join(str(max(c.values())) for c in counts[1:]))

def poly_add(a,b,d=1):
    m = max(len(a),len(b))
    return [(a[j] if j<len(a) else 0)+d*(b[j] if j<len(b) else 0) for j in range(m)]

def quotient_coeff(p,q,N):
    assert q[0] == 1
    ret = []
    for j in range(N+1):
        ret.append((p[j] if j < len(p) else 0) -
                   sum(q[r]*ret[j-r] for r in range(1,min(j+1,len(q)))))
    return ret

LIM = 72
Q = [[1],[1]]
for h in range(2,61):
    Q.append(poly_add(Q[-1],[0]+Q[-2],-1))

# Independent unrestricted depth count by walks on the H-vertex path.
walk_replay = 0
for h in range(1,61):
    v = [1]+[0]*(h-1)
    series = quotient_coeff([0]+Q[h-1],Q[h],LIM)
    for n in range(1,LIM+1):
        assert v[0] == series[n]
        if n <= N:
            assert sum(a for k,a in hc[n].items() if k<=h) == v[0]
        for _ in range(2):
            v = [(v[i-1] if i else 0)+(v[i+1] if i+1<h else 0) for i in range(h)]
        walk_replay += 1
print("Exact continued-fraction/path-walk coefficient matches:",walk_replay)

# Independent bounded-count grammar specialized to empty or a sequence of
# branches. Also check unary-tower coefficient quotient and finite m fibers.
qcheck=0
u=()
for h in range(1,N+1):
    u=(u,)
    eq,lt=gf(u)
    assert eq==tuple(quotient_coeff([0]*(h+1)+[1],Q[h],N))
    assert lt==tuple(quotient_coeff([0]+Q[h-1],Q[h],N))
    qcheck+=2*(N+1)

for m in range(1,7):
    a=((),)*m
    for k in range(1,6):
        v=(a,)*k
        eq,_=gf(v)
        p=(0,)*(1+(m+1)*k)+(1,)
        inv=tuple(quotient_coeff([1],[1]+[-1]*m,N))
        x=ONE
        for _ in range(k):
            x=mul(x,inv)
        assert eq==mul(p,x)
        qcheck+=N+1
print("Exact unary and finite-exponent fibre coefficient matches:",qcheck)

# Coefficientwise independent tests of the two injections in the paper.
depth = [tuple(sum(a for k,a in hc[n].items() if k<=h)
               for n in range(N+1)) for h in range(N+1)]
inj_prefix=inj_marker=0
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
for v in V:
    h=height(v)
    eq,lt=gf(v)
    residual=sub(depth[h],lt)
    lhs=mul(eq,reciprocal(depth[h-1]))
    assert all(a<=b for a,b in zip(lhs,residual))
    inj_prefix+=N+1
    if v:
        a,tail=v[0],v[1:]
        lhs=mul(reciprocal(gf(a)[1]),
                mul(sub(depth[h-1],gf(a)[1]),sub(depth[h],gf(tail)[1])))
        assert all(a<=b for a,b in zip(lhs,residual))
        if not tail: assert lhs==residual
        inj_marker+=N+1
print("Exact capped tail-injection coefficient comparisons:",inj_prefix,inj_marker)

@lru_cache(None)
def at(v,z):
    p=Fraction(1)
    t=Fraction(0)
    for a in v:
        eq,lt=at(a,z)
        assert 0<=lt<1
        t+=p/(1-lt)
        p*=eq/(1-lt)
    return z*p,z*t

def caps(h,z):
    a=[Fraction(0)]
    b=[Fraction(1),Fraction(1)]
    for i in range(1,h+1):
        a.append(z/(1-a[-1]))
        if i>1: b.append(b[-1]-z*b[-2])
    assert 0 < a[-1] < 1
    return a[-1],b[-1]

checks=0
for v in V:
    h=height(v)
    for z in (Fraction(1,4),Fraction(1,4)+Fraction(1,16*(h+1)**2)):
        B,q=caps(h,z)
        Av,Hv=at(v,z)
        assert 0 < Av <= B-Hv
        assert Av <= q*(B-Hv)
        checks+=1
print("Exact cap-hazard rational comparisons:",checks)

print("All comparisons passed.")
