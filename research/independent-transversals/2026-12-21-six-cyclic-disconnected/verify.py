#!/usr/bin/env python3
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

P = range(6)
CYCLE = tuple(frozenset((i,(i+1)%6)) for i in P)
M2 = tuple((i,j) for i,j in combinations(P,2) if CYCLE[i].isdisjoint(CYCLE[j]))
M3 = tuple(t for t in combinations(P,3)
           if len(set().union(*(CYCLE[i] for i in t))) == 6)
assert len(M2)==9 and len(M3)==2

def force(B):
    edges=[CYCLE[i] for i,x in enumerate(B) if x]
    wedges=[i for i in P if B[i] and B[(i+1)%6]]
    # Literal deletion, not the graph type classification.
    V5=sum(not any(v not in edge for edge in edges) for v in P)
    p=sum(e.isdisjoint(f) for e,f in combinations(edges,2))
    q=sum(len(set().union(*t))==6 for t in combinations(edges,3))
    Q=36*(not edges)-V5
    R=30-32*len(edges)+34*p-36*q
    return Q, R, wedges

def finite_masks():
    nonempty=0
    f=Counter()
    for B in product((0,1),repeat=6):
        Q,R,ws=force(B)
        if not ws:
            assert Q==R
        else:
            nonempty+=1
            for i in ws:
                a,c,d,b=(B[(i+j)%6] for j in (2,3,4,5))
                assert 3*(Q-R)>=len(ws)*(48-52*a*b-54*(c+d)),B
                f[(a,b,c,d)]+=1
    assert len(f)==16 and sum(f.values())==96
    tight=Counter()
    for bits in product((0,1),repeat=6):
        if any(not (bits[i] or bits[(i-1)%6]) for i in P):
            continue
        missing=[j for j,b in enumerate(bits) if not b]
        sizes=tuple(sorted((missing[(i+1)%len(missing)]-j)%6 or 6
                           for i,j in enumerate(missing)))
        tight[sizes]+=1
    assert tight=={():1,(6,):6,(2,4):6,(3,3):3,(2,2,2):2}
    print("Cycle conflict masks: 64; masks having wedges:",nonempty,
          "; marked wedges:",sum(f.values()),"; all tight shell types:",dict(tight))

def scaled(e,k):
    return 480*k**3-128*k*k*sum(e)+34*k*sum(e[i]*e[j] for i,j in M2)-9*sum(
        e[i]*e[j]*e[l] for i,j,l in M3)

def complete(w,k):
    A=list(w); z=scaled(w,k)
    for i in P:
        cap=2*k-max(A[(i-1)%6],A[(i+1)%6])
        assert cap>=A[i]
        if cap>A[i]:
            A[i]=cap; now=scaled(A,k)
            assert now<z
            z=now
    assert all(max(A[(i-1)%6],A[(i+1)%6])+A[i] == 2*k for i in P)
    missing=[i for i in P if A[i]+A[(i+1)%6]<2*k]
    if missing:
        assert len(missing)==2 and (missing[1]-missing[0])%6==3
        j=(missing[0]+1)%6
    else:
        j=0
    a,b=A[j],A[(j+3)%6]
    assert A[j:]+A[:j] == [a,2*k-a,a,b,2*k-b,b]
    x=2*k-a-b; y=a-b
    assert 0<=x<=2*k and 4*z == 140*x*k*k+52*x*x*k-9*x**3+(48*k+9*x)*y*y
    assert z>=0 and (z==0)==(A==[k]*6)
    assert (not scaled(w,k))==(list(w)==[k]*6)

def scalar():
    n=0
    for k in range(1,5):
        for W in product(range(2*k+1),repeat=6):
            if any(W[i]+W[(i+1)%6]>2*k for i in P):continue
            complete(W,k); n+=1
    rng=Random(628196)
    m=0
    for k in (7,11,29,41,1009):
        for _ in range(300):
            W=[0]*6
            ids=list(P); rng.shuffle(ids)
            for i in ids:
                W[i]=rng.randrange(2*k-max(W[(i-1)%6],W[(i+1)%6])+1)
            if rng.randrange(2):W=[W[(-i)%6] for i in P]
            complete(W,k); m+=1
    margin=0
    for k in range(1,82):
        for a in range(k+1):
            for b in range(k+1-a):
                u,v=F(a,k),F(b,k)
                assert u*v*(1-u-v)<=F(1,27)
                margin+=1
    assert F(5,8)-6*F(5,54)==F(5,72)
    print("Exact cyclic polytope controls:",n,m,"; exact triangle scalar cases:",margin)

def key(i,j):return tuple(sorted((i,j)))
def pairlist_cycle():return tuple(tuple(sorted(e)) for e in CYCLE)

def split(d,cyclic_groups):
    s=2*d; E=set()
    for group in cyclic_groups:
        for a,b in zip(group,group[1:]+group[:1]):
            for x,y in product(range(d),repeat=2):
                E.add(key(a*s+x,b*s+d+y))
    return E

def fixture_biquota(d):
    assert d%2==0
    s=2*d
    return {key(i*s+x,(i+1)%6*s+y) for i in P for x,y in product(range(s),repeat=2)
            if x//(d//2)==y//(d//2)}

def double_part(d):
    s=2*d
    return {key(i*s+x,(i+1)*s+(x+j)%s) for i in (0,2,4) for x in range(s) for j in range(d)}

def random_graph(d, allowed, rng):
    s=2*d
    avail=[key(i*s+x,j*s+y) for i,j in allowed for x,y in product(range(s),repeat=2)]
    rng.shuffle(avail); deg=[d]*(6*s); E=set(); prob=rng.randrange(2,10)
    for x,y in avail:
        if rng.randrange(10)<prob and deg[x] and deg[y]:
            E.add((x,y)); deg[x]-=1; deg[y]-=1
    return E

def independent(d,E,I):
    s=2*d; A=[0]*(6*s)
    for a,b in E:
        A[a]|=1<<b
        A[b]|=1<<a
    masks=[((1<<s)-1)<<(i*s) for i in I]
    def rec(i,forbid):
        if i==len(masks):return 1
        allowed=masks[i]&~forbid
        result=0
        while allowed:
            low=allowed&-allowed; allowed^=low
            result+=rec(i+1,forbid|A[low.bit_length()-1])
        return result
    return rec(0,0)

def local_cycle(d,E):
    s=2*d; frequencies=Counter(); tails=defaultdict(int); situations=Counter(); k=60
    for X in product(*(range(s*i,s*(i+1)) for i in P)):
        B=tuple(int(key(X[i],X[(i+1)%6]) in E) for i in P)
        frequencies[B]+=1
        Q,R,W=mask_basis[B]
        for i in W:
            triple=(i,X[i],X[(i+1)%6],X[(i+2)%6])
            tails[triple]+=(Q-R)*(k//len(W))
            situations[triple]+=1
    mass=tuple(F(sum(B[i]*a for B,a in frequencies.items()),(s**6))*4 for i in P)
    actual=sum(a*mask_basis[B][1] for B,a in frequencies.items())
    assert F(actual,s**6)==scaled(mass,1)/16
    for signature,t in situations.items():
        assert t == s**3 and 3*tails[signature]>=8*k*t
    Q=sum(a*mask_basis[B][0] for B,a in frequencies.items())
    A6=independent(d,E,list(P))
    A5=sum(independent(d,E,[j for j in P if j!=i]) for i in P)
    assert Q==36*A6-s*A5 and 18*A6>=d*A5
    if not Q:
        assert all(m==1 for m in mass) and not situations
    return s**6, len(situations), sum(m>1 for m in mass), Q==0

mask_basis={B:force(B) for B in product((0,1),repeat=6)}
def sample():
    rng=Random(660772)
    output=Counter()
    cyc=list(pairlist_cycle())
    cases=[(1,split(1,[list(P)])),(2,split(2,[list(P)])),
           (2, fixture_biquota(2)),(3,double_part(3)),
           (3,split(3,[list(P)[::-1]]))]
    cases += [(d,random_graph(d,cyc,rng)) for d in (1,2,3) for _ in range(10)]
    for d,E in cases:
        samples,wedges,heavy,zero=local_cycle(d,E)
        output.update({"cyclic graphs":1,"full conflict tuples":samples,
             "fixed actual wedges verified":wedges,
             "heavy interfaces":heavy,"equalities":int(zero)})

    for sizes in ((5,1),(4,2),(3,3),(3,2,1),(2,2,2),(2,1,1,1,1)):
        ids=[]
        at=0
        for m in sizes:
            ids.append(list(range(at,at+m)))
            at+=m
        allowed=[e for I in ids for e in combinations(I,2)]
        for d in (1,2,3):
            for _ in range(7):
                E=random_graph(d,allowed,rng)
                A6=independent(d,E,list(P))
                A5=sum(independent(d,E,[j for j in P if j!=i]) for i in P)
                assert 18*A6>d*A5
                if sizes==(5,1):
                    I=list(range(5))
                    C5=independent(d,E,I)
                    C4=sum(independent(d,E,[j for j in I if j!=i]) for i in I)
                    assert F(35*C5-2*d*C4,(2*d)**5)>=F(5,72)
                    output["5+1 literal margins"]+=1
                output["strict disconnected graphs"]+=1
    print(dict(output))

if __name__ == "__main__":
    finite_masks()
    scalar()
    sample()
