#!/usr/bin/env python3
"""Independent integer arithmetic check. No numerical complex exponentials."""
from itertools import product
from math import comb, gcd
from random import Random
from fractions import Fraction as Q

G0 = (0, 0)
def add(a, b): return (a[0]+b[0], a[1]+b[1])
def neg(a): return (-a[0], -a[1])
def sub(a,b): return add(a,neg(b))
def scale(a, q): return (q*a[0],q*a[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def gsum(g):
    z = G0
    for a in g: z = add(z,a)
    return z
def at(p,n): return p[n] if n < len(p) else G0
def dif(p,q): return tuple(sub(at(p,k),at(q,k)) for k in range(max(len(p),len(q))))
def degree(p): return next((i for i in reversed(range(len(p))) if p[i]!=G0), -1)
def translate(p,t):
    return tuple(gsum(scale(p[j], comb(j,i)*t**(j-i))
                      for j in range(i,len(p))) for i in range(len(p)))
def horner_shift(p,t):
    a = ()
    for c in reversed(p):
        a = tuple(add(scale(at(a,k),t),(a[k-1] if k>0 else c))
                  for k in range(len(a)+1))
    return a
def keys(p,d):
    v=(1,0); l=[]
    for a in p:
        l.append(mul(a,v)[0]); v=mul(v,d)
    return tuple(reversed(l))
def prod(p,q):
    return tuple(gsum(mul(p[j],q[i-j]) for j in range(max(0,i-len(q)+1),min(i,len(p)-1)+1))
                 for i in range(len(p)+len(q)-1))
def trim(p): return p[:degree(p)+1]

rng = Random(134290)
directions=[(x,y) for x,y in product(range(-18,19),repeat=2) if gcd(x,y)==1]
rng.shuffle(directions)
phase_cases=phase_comparisons=shifts_same=0
for d in range(2,10):
    for trial in range(96):
        n = 3 + trial%4
        phases = set()
        while len(phases)<n:
            di = d if len(phases)<2 else 1+rng.randrange(d)
            a=(rng.randrange(-3,4),rng.randrange(-3,4))
            if a==G0:continue
            p=(G0,)+tuple((rng.randrange(-3,4),rng.randrange(-3,4)) for _ in range(di-1))+(a,)
            phases.add(p+(G0,)*(d-di))
        phases=sorted(phases)
        for w in directions:
            k=[keys(p,w) for p in phases]
            if max(x[0] for x in k)<=0:continue
            if len({x[:-1] for x in k})<n:continue
            win=k.index(max(k))
            gap=dif(translate(phases[win],-1),translate(phases[win],-2))
            if not keys(gap,w)[1]:continue
            break
        else: raise AssertionError("no exact rational ray in fixture")
        phase_cases+=1
        assert degree(phases[win])==d
        assert degree(gap)==d-1 and gap[d-1]==scale(phases[win][d],d)
        for j in (1,2):
            qs=[translate(p,-j) for p in phases]
            assert all(q==horner_shift(p,-j) for p,q in zip(phases,qs))
            z=[keys(q,w) for q in qs]
            assert sorted(range(n),key=z.__getitem__)==sorted(range(n),key=k.__getitem__)
            shifts_same+=n
            phase_comparisons+=n*(n-1)//2

rational_checks=rational_fixed=0
for i in range(4096):
    def poly(d):
        while True:
            p=tuple((rng.randrange(-5,6),0) for _ in range(d+1))
            if p[-1]!=G0:return p
    a,b=poly(i%6),poly((i//6)%6)
    if i%11==0: a=tuple(scale(v,(i%7)+1) for v in b)
    qa1,qa2=[horner_shift(a,-j) for j in (1,2)]
    qb1,qb2=[horner_shift(b,-j) for j in (1,2)]
    fixed=trim(dif(prod(qa1,qb2),prod(qa2,qb1)))==()
    constant=degree(a)==degree(b) and all(mul(at(a,k),b[-1])==mul(at(b,k),a[-1])
                                          for k in range(max(len(a),len(b))))
    assert fixed==constant
    rational_checks+=1;rational_fixed+=fixed

pair_checks=0
for d in range(2,11):
    for trial in range(128):
        lead=(rng.choice((-3,-2,-1,1,2,3)),rng.randrange(-4,5))
        p=tuple((rng.randrange(-5,6),rng.randrange(-5,6)) for _ in range(d))+(lead,)
        q1,q2=[dif((G0,(1,0)),horner_shift(p,-j)) for j in (1,2)]
        alpha=(rng.choice((-2,-1,1,2)),rng.randrange(-2,3))
        beta=alpha if trial%2 else add(alpha,(1,0))
        v=dif(tuple(mul(alpha,q) for q in q1),tuple(mul(beta,q) for q in q2))
        assert degree(v)==(d-1 if alpha==beta else d)
        assert v[d]==mul(sub(beta,alpha),lead)
        if alpha==beta:assert v[d-1]==neg(scale(mul(lead,alpha),d))
        pair_checks+=1

# For alpha=i*pi*k the exponential shift multipliers are exactly parity signs.
# At most one term on each side may have a given non-polynomial residue vector.
samples=[(k,) for k in range(-9,10) if k]+[(-3,-1,1,3),(-6,-2,2,6),(1,2,4),(-4,-2,2,4),(-3,-1,1,3,5)]
groups=matches=unmatched=0
for ks in samples:
    work={}
    for side,k in product((1,2),ks):
        v=tuple(k*((-1)**abs(side*r)) for r in ks)
        work.setdefault(v,[]).append((side,k))
    for group in work.values():
        assert len(group)<=2 and len({j for j,_ in group})==len(group)
        groups+=1
        if len(group)==2:
            matches+=1
            (j,k),(l,m)=group
            assert j==1 and l==2 and all(k*(-1)**abs(r)==m for r in ks)
        else:unmatched+=1
# True cancellation example: q=1, k=±2, a=1/2 gives
# exp(i*pi*k*a)=-1, while the affine residual has intercept 3/4.
for k in (-2,2): assert (-1)**abs(k//2)==-1

affine_checks=0
for a,b,x,u,v in product(map(Q,range(-3,4)),repeat=5):
    a=a/2
    F=lambda z:a*z+b
    direct=F(x-F(x-1)-u)+F(x-F(x-2)-v)
    split=2*a*(1-a)*x+3*a*a+2*(1-a)*b-a*(u+v)
    assert direct==split
    if a==2*a*(1-a) and b==3*a*a+2*(1-a)*b:assert (a,b)==(0,0)
    affine_checks+=1

print('exposed phase fixtures',phase_cases,'two-shift leading order pairs',phase_comparisons,'binomial/Horner shifts',shifts_same)
print('exact rational shift identities',rational_checks,'constant cases',rational_fixed,'nonlinear residual coefficient checks',pair_checks)
print('exact parity-code groups',groups,'matched',matches,'unmatched',unmatched,'affine and remainder checks',affine_checks)
