from fractions import Fraction as F
from bisect import bisect_right, insort
from itertools import permutations, product
from random import Random

def live(ds):
    state = []
    for j in range((len(ds)+1)//2):
        u = ds[max(0, 2*j-1)]
        assert u not in state
        insort(state, u)
        if j:
            k = bisect_right(state, ds[2*j])
            if k < len(state):
                state.pop(k)
    return len(state)

def points(ds):
    return [((i+1)//2+1, 1-x, 1 if i==0 or i%2 else -1)
            for i,x in enumerate(ds)]

def upper_dp(ds):
    pts = points(ds)
    # A cut uses a nonincreasing vertical threshold; choose an
    # inclusive threshold from the available heights or an empty sentinel.
    cuts = sorted({y for _,y,_ in pts} | {F(2)})
    best = [0]*len(cuts)
    for j in range(1,(len(ds)+1)//2+1):
        uplink = [max(best[k:]) for k in range(len(cuts))]
        best = [uplink[k] + sum(s for t,y,s in pts if t==j and y>=c)
                for k,c in enumerate(cuts)]
    return max(best)

def max_direct_matching(ds):
    pts = points(ds)
    s = [(t,y) for t,y,e in pts if e==1]
    d = [(t,y) for t,y,e in pts if e==-1]
    best = 0
    def visit(i,used):
        nonlocal best
        if i==len(d):
            best=max(best,len(used)); return
        visit(i+1,used)
        for j,(t,y) in enumerate(s):
            if j not in used and t<=d[i][0] and y<=d[i][1]:
                visit(i+1, used | {j})
    visit(0,set())
    return len(s)-best

paths=splits=0
for perm in permutations(range(1,8)):
    seq=tuple(F(x,8) for x in perm)
    old=0
    for m in range(1,5):
        ds=seq[:2*m-1]
        v=live(ds)
        assert v==upper_dp(ds)==max_direct_matching(ds)
        assert old<=v<=old+1
        old=v
        paths+=1
        for a in range(1,m):
            # Drop the first demand in the fresh compared block.
            fresh=(ds[2*a-1],)+ds[2*a+1:]
            assert 0<=v-live(ds[:2*a-1])<=live(fresh)
            splits+=1
rng=Random(102188)
for _ in range(1400):
    m=rng.randrange(5,10)
    ds=tuple(F(x,2*m) for x in rng.sample(range(1,2*m),2*m-1))
    assert live(ds)==upper_dp(ds)==max_direct_matching(ds)
    paths+=1
print("rank prefixes/matching checks",paths,"pathwise fresh-block comparisons",splits)

covs=moment=0
def joint(x,y):
    ts=sorted(set((F(0),x,y,F(1))))
    return sum((b-a)*(int((a+b)/2<=x)-x)*(int((a+b)/2<=y)-y)
               for a,b in zip(ts,ts[1:]))
for m in range(1,71):
    for l in range(m,71):
        z=sum((2 if i>1 else 1)*joint(F(i,m),F(i,l)) for i in range(1,m+1))
        assert z==F(m*m-1,3*l)-F(m-1,m*l)
        covs+=1
        p=sum(F(i,m)-F(i,l) for i in range(1,m+1))
        assert p==F((m+1)*(l-m),2*l) and p<=l-m
        moment+=1
print("exact continuous covariance and switch-mass checks",covs,moment)

def band_optimum(ds, eps):
    pts=points(ds)
    m=(len(ds)+1)//2
    band=[p for p in pts if abs(F(p[0],m)+p[1]-1)<=eps]
    lower=[p for p in pts if F(p[0],m)+p[1]>1+eps]
    diag=sum(e for t,y,e in pts if F(t,m)+y>=1)
    best=0
    for flags in product((False,True),repeat=len(band)):
        mins=lower+[p for take,p in zip(flags,band) if take]
        score=sum(e for t,y,e in pts
                  if F(t,m)+y>1+eps or any(t>=s and y>=x for s,x,_ in mins))
        best=max(best,score-diag)
    return best

# Each coordinate uses disjoint rational supports, so ties never occur.
# Two outside atoms deliberately exercise the same sentinel value.
m=3
eps=F(1,5)
alph=[]
for k in range(2*m-1):
    i=points([F(0)]*(2*m-1))[k][0]
    vals=[F(1+k,160), F(139+k,160), F(i,m)+F(1-k,200)]
    assert all(0<x<1 for x in vals)
    alph.append(tuple(vals))
assert len(set(sum((list(xs) for xs in alph),[])))==15
checks=0
for e in (eps,F(1,9),F(1,4)):
    vals={ds:F(band_optimum(ds,e)) for ds in product(*alph)}
    mean=sum(vals.values())/len(vals)
    var=sum((x-mean)**2 for x in vals.values())/len(vals)
    ss=F(0)
    for k in range(2*m-1):
        time=points([F(0)]*(2*m-1))[k][0]
        inband=[abs(F(time,m)-v)<=e for v in alph[k]]
        for pref in product(*alph[:k]):
            marg=[]
            for z in alph[k]:
                outcomes=[vals[pref+(z,)+tail] for tail in product(*alph[k+1:])]
                marg.append(sum(outcomes)/len(outcomes))
            g0=next(g for g,q in zip(marg,inband) if not q)
            assert all(g==g0 for g,q in zip(marg,inband) if not q)
            assert all(abs(g-g0)<=1 for g in marg)
            gm=sum(marg)/len(marg)
            cv=sum((g-gm)**2 for g in marg)/len(marg)
            assert cv<=F(sum(inband),len(inband))
            assert cv<=sum((g-g0)**2 for g in marg)/len(marg)
            ss+=cv*F(1,3**k)
            checks+=1
    assert ss==var
print("exact finite band-conditioned martingale variance checks",checks)

# Independent algebra of the Gaussian limit and interpolation envelope.
brackets=gauss=0
for s,t,u in product(range(1,17),repeat=3):
    if s<=t<=u:
        K=lambda a,b: F(min(a,b)**2,3*max(a,b))
        assert K(s,u)*K(t,t)==K(s,t)*K(t,u)
        gauss+=1
for _ in range(2000):
    ca,cm,cb=sorted(rng.randrange(-100,100) for _ in range(3))
    ea,em,eb=sorted(rng.randrange(-100,100) for _ in range(3))
    xa,xm,xb=[rng.randrange(-100,100) for _ in range(3)]
    assert ca-ea-xa+(xa-xm)-(eb-ea)<=cm-em-xm<=cb-eb-xb+(xb-xm)+(eb-ea)
    brackets+=1
print("Gaussian Markov identity",gauss,"monotone centering brackets",brackets)
