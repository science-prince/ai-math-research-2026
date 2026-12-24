#!/usr/bin/env python3
"""Independent exact regression for MO 132405 extension, Python stdlib only.
Not evidence of global extremality by enumeration; the proof is in PROOF.md.
"""
from collections import Counter
from fractions import Fraction as F
from heapq import heapify, heappop, heappush
from itertools import combinations, product
from math import isqrt

def L(n, edges):
    a = [[0] * n for _ in range(n)]
    for i,j in edges:
        a[i][i] += 1
        a[j][j] += 1
        a[i][j] -= 1
        a[j][i] -= 1
    return a

def prufer(n, word):
    deg = [1] * n
    for u in word: deg[u] += 1
    h = [i for i in range(n) if deg[i] == 1]
    heapify(h)
    e = []
    for u in word:
        v = heappop(h)
        e.append((u,v))
        deg[u] -= 1
        if deg[u] == 1: heappush(h,u)
    e.append((heappop(h),heappop(h)))
    return e

def shape(n, e):
    adj = [set() for _ in range(n)]
    for u,v in e:
        adj[u].add(v)
        adj[v].add(u)
    def code(u, p):
        return "(" + "".join(sorted(code(v,u) for v in adj[u] if v != p)) + ")"
    return min(code(u, -1) for u in range(n))

def trees(n):
    seen = {}
    for w in product(range(n), repeat=n-2):
        e = prufer(n,w)
        seen.setdefault(shape(n,e),e)
    return tuple(seen.values())

def det(mat):
    # Independent fraction-free Bareiss determinant. No spectral estimates.
    a = [list(row) for row in mat]
    n = len(a)
    if not n: return 1
    sign, last = 1, 1
    for j in range(n-1):
        if a[j][j] == 0:
            v = next((v for v in range(j+1,n) if a[v][j]),None)
            if v is None: return 0
            a[j],a[v] = a[v],a[j]
            sign = -sign
        p = a[j][j]
        for i in range(j+1,n):
            for t in range(j+1,n):
                x,r = divmod(a[i][t]*p-a[i][j]*a[j][t],last)
                assert r == 0
                a[i][t] = x
            a[i][j] = 0
        last = p
    return sign*a[-1][-1]

def idet(mat, x):
    return det([[u-(x if i==j else 0) for j,u in enumerate(row)]
                for i,row in enumerate(mat)])

def inertia(mat):
    # Independent symmetric congruence, preserving negative/zero/positive
    # root counts; explicitly handles zero diagonals and repeated roots.
    a = [list(map(F,row)) for row in mat]
    neg = pos = zero = 0
    while a:
        sz = len(a)
        h = next((i for i in range(sz) if a[i][i]),None)
        if h is not None:
            p = a[h][h]
            neg += p < 0
            pos += p > 0
            z = [i for i in range(sz) if i != h]
            a = [[a[i][j]-a[i][h]*a[h][j]/p for j in z] for i in z]
            continue
        q = next(((i,j) for i in range(sz) for j in range(i+1,sz)
                  if a[i][j]),None)
        if q is None:
            zero += sz
            break
        u,v = q
        p = a[u][v]
        neg += 1
        pos += 1
        z = [i for i in range(sz) if i not in q]
        a = [[a[i][j]-(a[i][u]*a[v][j]+a[i][v]*a[u][j])/p for j in z]
             for i in z]
    return neg,zero,pos

def reduce_tree(l):
    hubs = [i for i,row in enumerate(l) if row[i]>1]
    m = [sum(l[i][j] == -1 and row[j] == 1 for j,row in enumerate(l))
         for i in hubs]
    core = [[l[i][j] - (m[ii] if i == j else 0) for j in hubs]
            for ii,i in enumerate(hubs)]
    return core,m

def quotient_int(core,m):
    k = len(m)
    p = [i for i,t in enumerate(m) if t]
    q = [[0]*(k+len(p)) for _ in range(k+len(p))]
    for i in range(k):
        for j in range(k):
            q[i][j] = core[i][j] + (m[i] if i==j else 0)
    for t,i in enumerate(p, k):
        q[i][t],q[t][i],q[t][t] = -m[i],-1,1
    return q

def compressed_inertia(core, m, x):
    # Schur via exact rational symmetric core, not quotient_int determinant.
    n = len(m)+sum(m)
    k = len(m)
    nz = sum(t>0 for t in m)
    ux = n-k-nz
    if x == 1:
        zs = [i for i,t in enumerate(m) if not t]
        nn,n0,np = inertia([[core[i][j]-(i==j) for j in zs] for i in zs])
        return nn+nz,n0+ux,np+nz
    b = [row[:] for row in core]
    for i in range(k):
        b[i][i] -= x+m[i]*x/(1-x)
    nn,n0,np = inertia(b)
    layers = nz+ux
    return nn+(layers if x>1 else 0),n0,np+(layers if x<1 else 0)

def exact_root(inertia_fn, i, lo, hi, steps):
    # i zero-based ascending. Count pivot zero separately so exact
    # rational and multiple roots can terminate rather than misbracket.
    for _ in range(steps):
        mid=(lo+hi)/2
        neg,z,_=inertia_fn(mid)
        if neg <= i < neg+z: return mid,mid
        if i < neg: hi=mid
        else: lo=mid
    return lo,hi

def matmul(a,b):
    n = len(a)
    return [[sum(a[i][k]*b[k][j] for k in range(n)) for j in range(n)]
            for i in range(n)]

def trace(a):
    return sum(row[i] for i,row in enumerate(a))

def check_exterior(n,edges,l,h):
    v = sorted(set(range(n))-set(h))
    e = sum(u in h and w in h for u,w in edges)
    r = sum(u in v and w in v for u,w in edges)
    a = n-1-e-r
    pending = set(v)
    components = []
    while pending:
        pending, q = pending-set([min(pending)]), [min(pending)]
        for x in q:
            ns={y for y in pending if l[x][y]}
            pending -= ns
            q.extend(sorted(ns))
        components.append(q)
    assert len(v) == r+len(components)
    assert a == sum(-l[x][y] for x in v for y in h)
    ell = len(h)-1-e
    assert sum(sum(-l[x][y] for x in q for y in h)-1 for q in components)==ell
    for q in components:
        t = sum(-l[x][y] for x in q for y in h)
        assert t>=1
        assert sum(l[x][x]>1 for x in q) <= len(q)-1+t-1
    assert sum(l[i][i]>1 for i in range(n)) <= len(h)+r+ell

def profile(core,n,variant):
    k = len(core)
    d = [core[i][i] for i in range(k)]
    weights = [isqrt(s*10**16) for s in d] if variant==0 else [i+1 for i in range(k)]
    available = n-2*k
    D = [2+available*w//sum(weights) for w in weights]
    for i in range(n-sum(D)): D[i]+=1
    assert min(D)>=2 and sum(D)==n
    return [t-1 for t in D]

def star5_integer_replay():
    k=5
    c=L(k,[(0,j) for j in range(1,k)])
    tested=0
    bracket_width=F(0)
    for n in (192,768,3072,12288):
        candidates=set()
        for offset in range(-8,5):
            center=n//3+offset
            q,r=divmod(n-center,4)
            leaves=[q]*(4-r)+[q+1]*r
            candidates.add((center,*leaves))
            for i in range(4):
                for j in range(i+1,4):
                    a=leaves[:]
                    a[i]-=1
                    a[j]+=1
                    candidates.add((center,*sorted(a)))
        intervals={}
        for d in sorted(candidates):
            m=[t-1 for t in d]
            lo=hi=F(0)
            for i in range(1,k):
                a,b=exact_root(lambda x: compressed_inertia(c,m,x),i,F(0),F(1),58)
                lo+=a
                hi+=b
            intervals[d]=(lo,hi)
            bracket_width=max(bracket_width,hi-lo)
            tested+=1
        target=(n//3-2,n//6,n//6,n//6+1,n//6+1)
        assert target in intervals
        assert all(intervals[target][1]<l for d,(l,h) in intervals.items() if d!=target), (n,target)
    print("STAR5",dict(orders=[192,768,3072,12288], exact_compared_profiles=tested,
      exact_root_brackets=4*tested, max_deficit_bracket_width=str(bracket_width)),flush=True)

def main():
    ns = {n:trees(n) for n in range(2,8)}
    assert [len(ns[n]) for n in ns]==[1,1,2,3,6,11]
    small = Counter()
    for n in range(3,8):
        for e in ns[n]:
            small["tree_shapes"]+=1
            l=L(n,e)
            c,m=reduce_tree(l)
            q=quotient_int(c,m)
            units = n-len(q)
            assert units>=0
            for x in range(-1,n):
                assert idet(l,x)==(1-x)**units*idet(q,x)
                small["equal_characteristic_samples"]+=1
            for x in [F(-1),F(0),F(1,16),F(1,2),F(1),F(5,4),F(2),
                      F(3),F(4),F(n),F(n+1)]:
                mat = [[F(t)-(x if i==j else 0) for j,t in enumerate(row)]
                       for i,row in enumerate(l)]
                assert inertia(mat)==compressed_inertia(c,m,x)
                small["full_vs_schur_inertias"]+=1
            for k in range(1,min(4,n-1)+1):
                for h in combinations(range(n),k):
                    check_exterior(n,e,l,set(h))
                    small["hub_subset_budgets"]+=1
    print("SMALL",dict(sorted(small.items())),flush=True)
    profiles = roots = pencils = 0
    third_max = F(0)
    for k,es in ns.items():
        for e in es:
            c=L(k,e)
            for n in (64,251,997,4099):
                for variant in (0,1):
                    m=profile(c,n,variant)
                    D=[t+1 for t in m]
                    q=quotient_int(c,m)
                    for x in range(-2,2*k-1):   # 2k+1 points identify both polynomials
                        p=[[(1-x)*y+((-x*D[i]+x*x) if i==j else 0)
                            for j,y in enumerate(row)] for i,row in enumerate(c)]
                        assert idet(q,x)==det(p)
                        pencils+=1
                    r=[[F(y,D[i]) for y in row] for i,row in enumerate(c)]
                    r2=matmul(r,r)
                    a,b=trace(r),trace(r2)
                    third=trace(matmul(r2,r))+sum(r2[i][i]/D[i] for i in range(k))
                    lsum=usum=F(0)
                    for i in range(1,k):
                        lo,hi=exact_root(lambda x: compressed_inertia(c,m,x),i,F(0),F(1),46)
                        lsum+=lo
                        usum+=hi
                        roots+=1
                    assert a-b <= lsum <= usum <= a-b+b*(a+1/F(min(D)))
                    # Diagnostic fourth-order scaled residual. Exact intervals,
                    # not an asserted fourth-order constant or global optimum.
                    third_max=max(third_max,n**4*max(abs(lsum-a+b-third),
                                                     abs(usum-a+b-third)))
                    profiles+=1
    print("PROFILE",dict(profiles=profiles, ordered_nonzero_root_brackets=roots,
      equal_characteristic_samples=pencils,
      upper_diagnostic_third_order_scaled_error_ceiling=-(-third_max.numerator//third_max.denominator)),
      flush=True)
    star5_integer_replay()

if __name__ == "__main__":
    main()
