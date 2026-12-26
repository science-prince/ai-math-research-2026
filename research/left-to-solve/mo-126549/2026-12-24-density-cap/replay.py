"""Independent literal units vs abstract envelopes, plus rational continuous paths."""
from itertools import combinations, combinations_with_replacement, product, accumulate
from fractions import Fraction as Q
from random import Random
from hashlib import sha256

rng = Random(53126549)
hashout = sha256()
counts = {}
def bump(k, n=1): counts[k] = counts.get(k, 0) + n

def envelope(U,L,K):
    n=len(K)
    C=[[max(0,K[j]-K[i]) for j in range(n)] for i in range(n)]
    e=[max(L[j]-C[i][j] for j in range(n)) for i in range(n)]
    h=[min(U[j]+C[j][i] for j in range(n)) for i in range(n)]
    return C,e,h

def check_grid(src, beta, caps, raw, more=False):
    n=len(caps)+1
    U=[sum(x<=i for x in src) for i in range(n)]
    L=[sum(beta*x<=i for x in src) for i in range(n)]
    K=[0,*accumulate(caps)]
    C,e,h=envelope(U,L,K)
    valid=[p for p,b in raw if all(x<=y for x,y in zip(b,caps))]
    possible=all(a<=b for a,b in zip(e,U))
    assert possible == bool(valid)
    bump("literal grid instances")
    hashout.update(bytes([beta,len(src),*src,*caps,possible]))
    if not possible: return
    bump("feasible literal grids")
    s=set(valid)
    assert tuple(e) in s and tuple(h) in s
    assert [min(p[i] for p in valid) for i in range(n)] == e
    assert [max(p[i] for p in valid) for i in range(n)] == h
    for a in range(n):
        v0=tuple(min(h[x],e[a]+C[a][x]) for x in range(n))
        v1=tuple(max(e[x],h[a]-C[x][a]) for x in range(n))
        assert v0 in s and v1 in s
        for b in range(a+1,n):
            lo=max(0,e[b]-h[a]); hi=min(C[a][b],h[b]-e[a])
            vals={p[b]-p[a] for p in valid}
            assert vals == set(range(lo,hi+1))
            assert v0[b]-v0[a] == hi and v1[b]-v1[a] == lo
            vb0=tuple(max(e[x],h[b]-C[x][b]) for x in range(n))
            vb1=tuple(min(h[x],e[b]+C[b][x]) for x in range(n))
            assert vb0 in s and vb1 in s
            assert vb0[b]-vb0[a] == hi and vb1[b]-vb1[a] == lo
            bump("exact interval ranges and both shared-end constructions")
            hashout.update(bytes([lo,hi]))
    if more:
        for ix in combinations(range(n),3):
            observed={tuple(p[i] for i in ix) for p in valid}
            for vals in product(*(range(e[i],h[i]+1) for i in ix)):
                can=all(vals[j]<=vals[i]+C[ix[i]][ix[j]] for i,j in product(range(3),repeat=2))
                assert (vals in observed) == can
                if can:
                    built=tuple(max(e[x],*(v-C[x][i] for i,v in zip(ix,vals))) for x in range(n))
                    assert built in s
                bump("triple pin checks")

def alloc(src,beta):
    n=beta*max(src)
    hist=set()
    for vec in product(*(range(x,beta*x+1) for x in src)):
        b=tuple(vec.count(j) for j in range(1,n+1))
        hist.add(b)
    return [((0,*accumulate(b)),b) for b in sorted(hist)]

for k in range(1,5):
    for src in combinations_with_replacement(range(1,4),k):
        raw=alloc(src,2)
        for j,cap in enumerate(product(range(3),repeat=2*max(src))):
            check_grid(src,2,cap,raw,j%128==0)
for k in range(1,6):
    for src in combinations_with_replacement(range(1,4),k):
        raw=alloc(src,3)
        for j in range(22):
            cap=tuple(rng.randrange(4) for i in range(3*max(src)))
            check_grid(src,3,cap,raw,j==0)

def cdf(pieces, x):
    v=Q(0)
    for a,b,w in pieces:
        if x>=b: v+=w
        elif x>a: v+=w*(x-a)/(b-a)
    return v

def quantile(pieces,p):
    v=Q(0)
    for a,b,w in pieces:
        if p<=v+w: return a+(b-a)*(p-v)/w
        v+=w
    raise AssertionError

def quantile_early(pieces,p,M):
    # Independently maximize the affine expression over each segment of the
    # inverse CDF, explicitly using both one-sided endpoints at flat gaps.
    v=Q(0); r=[]
    for a,b,w in pieces:
        if v>=p: break
        end=min(v+w,p)
        r.extend((a+(p-v)/M, a+(b-a)*(end-v)/w + (p-end)/M))
        v+=w
    return max(r)

def cap_early(pieces,x,M):
    # Direct minimization on CDF segments; independent of inverse CDF.
    knots=sorted({0,x,*(z for a,b,w in pieces for z in (a,b) if z<=x)})
    return min(cdf(pieces,z)+M*(x-z) for z in knots)

for case in range(48):
    t=rng.randrange(1,7)
    sizes=[rng.randrange(1,11) for i in range(t)]
    coord=Q(rng.randrange(5),9); pieces=[]
    for s in sizes:
        end=coord+Q(rng.randrange(1,21),9)
        pieces.append((coord,end,Q(s,sum(sizes))))
        coord=end+Q(rng.randrange(1,17),9)
    for M in (Q(1,17),Q(2,9),Q(5,11),Q(19,3)):
        prev=None
        levels=sorted(set([Q(k,42) for k in range(1,42)]+
                          list(accumulate(s[2] for s in pieces))[:-1]))
        for p in levels:
            h=quantile_early(pieces,p,M)
            q=quantile(pieces,p)
            assert q<=h<=q+p/M
            if prev:
                z,k=prev
                assert h-k>=(p-z)/M
            assert cap_early(pieces,h,M)==p
            earlier=h-Q(1,2**14)
            if earlier>=0: assert cap_early(pieces,earlier,M)<p
            assert cap_early(pieces,h+Q(1,2**14),M)>=p
            hashout.update(str((p,h)).encode()+b";")
            prev=(p,h)
            bump("exact continuous inverse-quantile tests")

# For each piecewise linear problem independently propagate possible CDF
# values through its knot sequence. Linear interpolation proves these
# one-dimensional propagation tests are exact over the entire half-line.
for case in range(176):
    beta=Q(rng.randrange(3,13),2)
    counts0=[rng.randrange(1,10) for i in range(rng.randrange(1,6))]
    q=Q(rng.randrange(4),5)
    pieces=[]
    for s in counts0:
        b=q+Q(rng.randrange(1,14),5)
        pieces.append((q,b,Q(s,sum(counts0))))
        q=b+Q(rng.randrange(1,10),5)
    T=beta*pieces[-1][1]
    dim=rng.randrange(1,9)
    caps=[Q(rng.randrange(0,12),11) for j in range(dim)]
    def cap(x):
        return sum(v*max(0,min(T*Q(i+1,dim),x)-T*Q(i,dim))
                   for i,v in enumerate(caps))
    grid=sorted({Q(0),T,*(T*Q(j,dim) for j in range(dim+1)),
                 *(a*m for l,r,w in pieces for a in (l,r) for m in (1,beta))})
    U=[cdf(pieces,x) for x in grid]; L=[cdf(pieces,x/beta) for x in grid]
    K=[cap(x) for x in grid]
    C,e,h=envelope(U,L,K)
    def propagate(pins):
        mn=mx=Q(0); inc=Q(0)
        for i,c in enumerate(K):
            a=max(L[i],pins[i]) if i in pins else L[i]
            b=min(U[i],pins[i]) if i in pins else U[i]
            mn=max(a,mn); mx=min(b,mx+c-inc)
            if mn>mx:return False
            inc=c
        return True
    # Split at boundaries of both source density and variable capacity.
    # The dual supremum is now exact affine endpoint maximization in p;
    # evaluate independently by inversion of the primal CDF envelope.
    mesh=[T*Q(j,dim) for j in range(dim+1)]
    cut=[]
    for a,b,w in pieces:
        zs=[a,*(z for z in mesh if a<z<b),b]
        for u0,u1 in zip(zs,zs[1:]):
            cut.append((u0,u1,cdf(pieces,u0),cdf(pieces,u1)))
    prev=None
    for p in sorted(set([Q(k,21) for k in range(1,21)]+[v1 for _,_,_,v1 in cut if v1<1])):
        candidates=[]
        for x0,x1,v0,v1 in cut:
            if v0>=p: break
            d=min(p,v1)
            xd=x0+(x1-x0)*(d-v0)/(v1-v0)
            candidates.extend([cap(x0)+p-v0,cap(xd)+p-d])
        j=max(candidates)
        if j>K[-1]:
            assert h[-1]<p
            bump("insufficient variable capacity levels")
            hashout.update(str(("no",p,j,K[-1])).encode()+b";")
            continue
        for x0,x1 in zip(mesh,mesh[1:]):
            k0,k1=cap(x0),cap(x1)
            if k0<j<=k1:
                hx=x0+(x1-x0)*(j-k0)/(k1-k0)
                break
        else: raise AssertionError((p,j))
        assert cap(hx)==j
        assert hx>=quantile(pieces,p)
        if prev:
            p0,hx0=prev
            assert cap(hx)-cap(hx0)>=p-p0
        prev=p,hx
        def ucheck(x):
            return min(cdf(pieces,z)+cap(x)-cap(z)
                       for z in set([Q(0),x]+[t for t in grid if t<=x]))
        assert ucheck(hx)==p
        if hx>Q(1,19100): assert ucheck(hx-Q(1,19100))<p
        bump("exact variable-capacity inverse tests")
        hashout.update(str((p,j,hx)).encode()+b";")
    can=propagate({})
    assert can == all(ei<=ui for ei,ui in zip(e,U))
    bump("piecewise-continuous cap fixtures")
    if not can: continue
    bump("feasible piecewise-continuous caps")
    for a,b in combinations(range(len(grid)),2):
        lo=max(0,e[b]-h[a]); hi=min(C[a][b],h[b]-e[a])
        for d in [lo-Q(1,191),lo,(lo+hi)*Q(1,2),hi,hi+Q(1,191)]:
            # For a fixed d, derive feasibility by direct forward propagation
            # of the intervals on the three parts, with the middle difference
            # imposed as G(b)-G(a)=d. Use both analytic extreme witnesses and
            # outside tests at every candidate anchor seen at LC/UC breakpoints.
            candidates={e[a],h[a],e[b]-d,h[b]-d,(e[a]+h[a])*Q(1,2)}
            assert any(propagate({a:g,b:g+d}) for g in candidates)==(lo<=d<=hi), (case,a,b,d,lo,hi,e[a],h[a],e[b],h[b],grid,K,candidates, U,L)
            bump("continuous pinned interval tests")
        hashout.update(str((lo,hi)).encode()+b";")

for M in (Q(1,5),Q(1,2),Q(3,4),Q(1),Q(3,2),Q(2),Q(5,2),Q(5)):
    top=1/M+M/4 if M<=2 else Q(1)
    tstar=min(Q(1),M/2)
    assert tstar+(1-tstar*tstar)/M==top
    for k in range(401):
        t=Q(k,400)
        actual=t+(1-t*t)/M
        assert actual == 1/M+M/4-(t-M/2)**2/M
        assert actual<=top
        bump("quadratic cap checks")

for k in sorted(counts):print(f"{k}: {counts[k]}")
print("transcript SHA256:", hashout.hexdigest())
print("PASS")
