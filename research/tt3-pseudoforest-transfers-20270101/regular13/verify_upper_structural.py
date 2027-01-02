"""Exact, optimizer-free replay of every upper certificate, the unique
24-graph, all nine single-reversal types and the carousel fractional cover."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from pathlib import Path
import gzip,re
E=list(combinations(range(13),2)); ix={e:i for i,e in enumerate(E)}
V=set(range(13))
root=Path('.')
upper={}
for ln in (root/'exact-duals.tsv').read_text().splitlines():
    k,s,op,d,w=ln.split()
    upper[int(k)]=(s,int(op),int(d),tuple(map(int,w.split(','))))
assert len(upper)==10

def parts(A,T):
    out=[]
    while A:
        H={min(A)}
        while True:
            Q=H|{v for v in A if any(tuple(sorted((v,w))) in T for w in H)}
            if Q==H:break
            H=Q
        A=A-H;out.append(tuple(sorted(H)))
    return tuple(out)

def all_good(t,arc):
    a,b,c=t
    return not(arc(a,b)==arc(b,c)==arc(c,a))

total_checked=0
with gzip.open(root/'rt13.mckay.txt.gz','rt') as catalogue:
    hits={i:s.strip() for i,s in enumerate(catalogue) if i in upper}
for i,(s,opt,d,W) in sorted(upper.items()):
    assert s==hits[i] and len(W)==78 and d==2 and set(W)=={0,1,2}
    assert sum(W)==d*opt
    def arc(a,b):return s[ix[tuple(sorted((a,b)))]]==('1' if a<b else '0')
    for t in combinations(sorted(V),3):
        if all_good(t,arc):
            assert sum(W[ix[e]] for e in combinations(t,2))>=d
            total_checked+=1
    half={e for e,w in zip(E,W) if w==1}
    star=Counter(u for e in half for u in e)
    x,n=star.most_common(1)[0]
    assert n==len(half)==12 and half=={tuple(sorted((x,v))) for v in V-{x}}
    ones={e for e,w in zip(E,W) if w==2}
    P=parts(V-{x},ones)
    flip=None
    if opt==25:
        eligible=[(e,parts(V-{x},ones-{e})) for e in ones]
        (flip,P),=[(e,z) for e,z in eligible if sorted(map(len,z))==[4,4,4]]
    else:assert opt==24
    assert sorted(map(len,P))==[4,4,4]
    intra={e for B in P for e in combinations(B,2)}
    assert ones==intra|({flip} if flip else set())
    pattern=[]
    for R in permutations(P):
        bad={tuple(sorted((a,b))) for j in range(3) for a in R[j]
             for b in R[(j+1)%3] if not arc(a,b)}
        if bad==({flip} if flip else set()):pattern.append(R)
    assert len(pattern)==3
    R=min(pattern)
    if not flip:
        for B in R:
            assert sorted(sum(arc(v,w) for w in B if w!=v) for v in B)==[1,1,2,2]
            for v in B:
                assert arc(x,v)==(sum(arc(v,w) for w in B if w!=v)==2)
    print(i,'upper',opt,'center',x,'blocks',R,'cross_reversal',flip,flush=True)
# Fractional cover of the carousel by whole translation orbits, weight 1/2 per triple.
mass=Counter()
for a,b,c in [(1,4,5),(1,5,6),(2,2,4),(3,3,6)]:
    assert a+b==c<=6
    for d in (a,b,c):mass[d]+=F(1,2)
assert mass=={i:F(1) for i in range(1,7)}
replay=(root/'verify-all.actual.log').read_text()
checked={int(m.group(1)):25 for m in re.finditer(r'^noncarousel_lower_only (\d+)$',replay,re.M)}
for m in re.finditer(r'^lower24 (\d+)$',replay,re.M):
    checked[int(m.group(1))]=24
assert checked=={i:z[1] for i,z in upper.items()}
assert 'full 1495286 car 1 lower25 9 lower24 1 unresolved 0' in replay
assert replay.strip().endswith('ACTUAL_EXIT=0')
print('EXIT0',len(upper),'exact half-integer duals, TT tests',total_checked,
      'carousel orbit loads=',sorted(mass),'fractional value 26')
