#!/usr/bin/env python3
"""Finite exact checks; no numerical limiting/condition-number claim."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations, product
from math import gcd, prod
from random import Random

rng = Random(102017)


def froot(j, edges, n):
    seen = set()
    while j < n:
        if j in seen:
            return None
        seen.add(j)
        j = edges[j]
    return j - n


def forests(cols):
    n = len(cols)
    out = []
    for selected in product(*cols):
        tg, ww = zip(*selected)
        roots = tuple(froot(j, tg, n) for j in range(n))
        if None not in roots:
            out.append((roots, prod(ww)))
    return out


def possible(cols):
    n = len(cols)
    good = {j for j, edges in enumerate(cols) if any(i >= n for i, _ in edges)}
    while True:
        larger = good | {j for j, edges in enumerate(cols) if any(i in good for i, _ in edges)}
        if larger == good:
            return good
        good = larger


def matrices(cols, nm):
    n = len(cols)
    A = [[0]*n for _ in range(n)]
    K = [[0]*n for _ in range(nm)]
    for j, edges in enumerate(cols):
        for i, c in edges:
            A[j][j] += c
            if i < n:
                A[i][j] -= c
            else:
                K[i-n][j] += c
    return A, K


def invert(A):
    n = len(A)
    C = [list(map(Q, row))+[Q(i==j) for j in range(n)] for i, row in enumerate(A)]
    det = Q(1)
    for j in range(n):
        k = next((i for i in range(j, n) if C[i][j]), None)
        if k is None:
            return Q(0), None
        if k != j:
            C[j], C[k] = C[k], C[j]
            det = -det
        d = C[j][j]
        det *= d
        C[j] = [x/d for x in C[j]]
        for i in range(n):
            if i != j and C[i][j]:
                b = C[i][j]
                C[i] = [x-b*y for x,y in zip(C[i],C[j])]
    return det, [row[n:] for row in C]


def forest_prob(cols, nm):
    n = len(cols)
    ff = forests(cols)
    D = sum(v for _,v in ff)
    num = [[0]*n for _ in range(nm)]
    for labels, value in ff:
        for j, i in enumerate(labels):
            num[i][j] += value
    P = None if not D else [[Q(x,D) for x in row] for row in num]
    return D, P, len(ff)


def check(cols, nm):
    n = len(cols)
    A, K = matrices(cols,nm)
    Z, inv = invert(A)
    D, p, nf = forest_prob(cols,nm)
    assert Z == D
    good = possible(cols)
    assert bool(D) == (len(good)==n)
    if not D:
        # Restrict to states that can reach a marked sink. All exits to the
        # complement now have one additional trap label. Compare the original
        # positive-time absorption recurrence on this transient region.
        if good:
            ls = sorted(good)
            ix = {u:i for i,u in enumerate(ls)}
            m = len(ls)
            new = [[(ix[i] if i in ix else m+nm if i<n else m+i-n, c)
                    for i,c in cols[j]] for j in ls]
            z0, pp, _ = forest_prob(new,nm+1)
            assert z0 > 0
            AA, KK = matrices(new,nm+1)
            d0, ii = invert(AA)
            assert d0 == z0
            assert pp == [[sum(k*i[j] for k,i in zip(row,ii)) for j in range(m)] for row in KK]
        return False, nf
    assert inv is not None
    assert p == [[sum(k*i[j] for k,i in zip(row,inv)) for j in range(n)] for row in K]
    assert all(sum(row[j] for row in p)==1 for j in range(n))
    # Normalizing, or common rescaling of individual columns, must not change
    # the marked response.
    scales = [Q(j+2, 3*j+1) for j in range(n)]
    qcols = [[(i, c*scales[j]) for i,c in col] for j,col in enumerate(cols)]
    z0, q, _ = forest_prob(qcols,nm)
    assert Q(z0) == D*prod(scales) and p == q
    return True, nf


ok = singular = nf = 0
for n, alphabet in [(2,range(3)),(3,range(2))]:
    rows = [a for a in product(alphabet,repeat=n+1) if any(a)]
    for mat in product(rows,repeat=n):
        cols = [[(i,c) for i,c in zip([i for i in range(n) if i!=j]+[n+2*j,n+2*j+1],a) if c]
                for j,a in enumerate(mat)]
        flag, f = check(cols, 2*n)
        ok += flag
        singular += not flag
        nf += f
assert ok + singular == 4051
trop_inputs = []
tvchecks = 0
largest = Q(0)
for n, count in [(3,80),(4,216),(5,80),(6,32)]:
    for _ in range(count):
        cols = [[(i,c) for i in [i for i in range(n) if i!=j]+[n+2*j,n+2*j+1]
                 if (c:=rng.randrange(5)) > 1] for j in range(n)]
        cols = [col or [(n+2*j,1)] for j,col in enumerate(cols)]
        flag, f = check(cols,2*n)
        ok += flag
        singular += not flag
        nf += f
        if n==3:
            trop_inputs.append(cols)
        if not flag:
            continue
        _, P, _ = forest_prob(cols,2*n)
        spread = Q(1)
        out = []
        for col in cols:
            rr = [Q(rng.randrange(1,10),rng.randrange(1,10)) for _ in col]
            spread *= max(rr)/min(rr)
            out.append([(i,c*r) for (i,c),r in zip(col,rr)])
        _, PP, _ = forest_prob(out,2*n)
        for j in range(n):
            tv = sum(abs(a[j]-b[j]) for a,b in zip(P,PP))/2
            assert (1+tv)**2 <= spread*(1-tv)**2
            tvchecks += 1
            largest = max(tv, largest)
print("literal rational networks",ok+singular,"absorbing",ok,"singular/trap",singular,"legal forests",nf)
print("exact column TV certificates",tvchecks,"largest TV in tests",largest)

# Independent symbolic determinant calculation (permutation expansion) versus
# path-weight enumeration, preserving even nonvertex exponent coefficients.
zero = (0,0)

def add(a,b,k=1):
    u = a.copy()
    for s,c in b.items():
        u[s] = u.get(s,0)+k*c
    return {s:c for s,c in u.items() if c}


def mul(a,b):
    u = defaultdict(int)
    for (i,j), c in a.items():
        for (k,l), d in b.items():
            u[i+k,j+l] += c*d
    return {s:c for s,c in u.items() if c}


def symdet(A):
    o = {}
    n = len(A)
    for q in permutations(range(n)):
        sign = (-1)**sum(q[i]>q[j] for i in range(n) for j in range(i+1,n))
        term = {zero: sign}
        for i,j in enumerate(q):
            term = mul(term, A[i][j])
        o = add(o,term)
    return o


def symbolic(cols, nm):
    n = len(cols)
    A = [[{} for _ in range(n)] for _ in range(n)]
    K = [[{} for _ in range(n)] for _ in range(nm)]
    for j,col in enumerate(cols):
        for i, c, s in col:
            term = {s:c}
            A[j][j] = add(A[j][j], term)
            if i<n:
                A[i][j] = add(A[i][j],term,-1)
            else:
                K[i-n][j] = add(K[i-n][j],term)
    D = symdet(A)
    B = [[{} for _ in range(n)] for _ in range(nm)]
    # One rank-one mark subtraction, even when the terminal label has
    # several possible tails: use linearity of the cofactor coefficient.
    for i in range(nm):
        for j in range(n):
            for t in range(n):
                if K[i][t]:
                    G = [row.copy() for row in A]
                    G[j][t] = add(G[j][t],K[i][t],-1)
                    B[i][j] = add(B[i][j], add(D,symdet(G),-1))
    F = {}
    N = [[{} for _ in range(n)] for _ in range(nm)]
    for ed in product(*cols):
        it,ww,aa = zip(*ed)
        rr = tuple(froot(j,it,n) for j in range(n))
        if None in rr:
            continue
        s = tuple(map(sum,zip(*aa)))
        t = {s:prod(ww)}
        F = add(F,t)
        for j,i in enumerate(rr):
            N[i][j] = add(N[i][j],t)
    assert F==D and N==B
    assert all(c>0 for c in D.values())
    return D,B


def lower_faces(D):
    # Independent complete slope subdivision for exactly two parameters.
    aa = sorted(D)
    ss = sorted({Q(b[0]-a[0], a[1]-b[1]) for i,a in enumerate(aa)
                 for b in aa[i+1:] if a[1]!=b[1]
                 and Q(b[0]-a[0], a[1]-b[1]) > 0})
    cuts = [Q(0)]+ss+[ss[-1]+2 if ss else Q(2)]
    ans = {}
    for t in ss+[(a+b)/2 for a,b in zip(cuts,cuts[1:])]:
        ee = {a:t.denominator*a[0]+t.numerator*a[1] for a in aa}
        lo = min(ee.values())
        face = tuple(a for a in aa if ee[a]==lo)
        ans[face] = (t.denominator,t.numerator)
    return ans


def cutoff_weight(s, ab):
    return ab[0]**s[0]*ab[1]**s[1]


def evaluate(poly, ab, chosen=None):
    return sum(c*cutoff_weight(s,ab) for s,c in poly.items() if chosen is None or s in chosen)


def eval_graph(cols, ab):
    return [[(i,c*cutoff_weight(a,ab)) for i,c,a in col] for col in cols]


nnz = faces = ray_checks = distinct_profiles = 0
for literal in trop_inputs:
    n = len(literal)
    cols = [[(i,c,(rng.randrange(5),rng.randrange(5))) for i,c in col]
            for col in literal]
    D, B = symbolic(cols,2*n)
    nnz += len(D)
    if not D:
        continue
    ff = lower_faces(D)
    faces += len(ff)
    for face, u in ff.items():
        k = (Q(2,3),Q(3,2))
        base = min(a[0]*u[0]+a[1]*u[1] for a in D)
        eps = Q(1,17)
        z = tuple(k0*eps**u0 for k0,u0 in zip(k,u))
        pf = evaluate(D,k,face)
        loss = sum(c*cutoff_weight(a,k)*eps**(a[0]*u[0]+a[1]*u[1]-base)
                   for a,c in D.items() if a not in face)
        assert (evaluate(D,z)/eps**base) == pf+loss
        ee, P, _ = forest_prob(eval_graph(cols,z),2*n)
        assert ee == evaluate(D,z)
        PP = [[evaluate(p,k,face)/pf for p in row] for row in B]
        for j in range(n):
            tv = sum(abs(a[j]-b[j]) for a,b in zip(P,PP))/2
            assert tv <= loss/(pf+loss)
            ray_checks += 1
        if len(face)>1:
            constant = len({tuple(Q(p.get(a,0),D[a]) for row in B for p in row)
                            for a in face})==1
            # Vary a generic coefficient tilt. For samples where outputs
            # differ, confirm that the interior family is witnessed.
            M = len(D)+max(a[0] for a in D)+1
            ps = {tuple(evaluate(p,(q,q**M),face)/evaluate(D,(q,q**M),face)
                        for row in B for p in row) for q in map(Q,(1,2,3,5))}
            assert not constant or len(ps)==1
            distinct_profiles += len(ps)>1

# Nonvertex must be included although extremal vertices agree.
# 2 is the physical exit label from state 0; 3 from state 1.
C = [[(1,1,(0,0)),(2,1,(2,0)),(2,1,(0,2))],
     [(0,1,(0,0)),(3,1,(1,1))]]
D,B = symbolic(C,2)
fs = lower_faces(D)
assert len(fs)==3 and ((0,2),(1,1),(2,0)) in fs
for a in [(0,2),(2,0)]:
    assert all(p.get(a,0)==0 for p in B[1])
assert all(p[(1,1)]==D[(1,1)] for p in B[1])
inside_count = 0
for a in range(1,22):
    for b in range(1,22):
        g = Q(a*b,a*a+a*b+b*b)
        assert 0<g<=Q(1,3) and (g==Q(1,3))==(a==b)
        branch = ((0,2),(1,1),(2,0))
        assert all(evaluate(p,(Q(a),Q(b)),branch)/evaluate(D,(Q(a),Q(b)),branch)==g for p in B[1])
        inside_count += 1

# Exact equality in sharp TV: exit at 0 or travel to a certain exit at 1.
equality_count = 0
for m in range(2,36):
    for n in range(1,m):
        r=Q(m,n)
        _, p, _ = forest_prob([[(2,1),(1,r)],[(3,1)]],2)
        _, q, _ = forest_prob([[(2,r),(1,1)],[(3,1)]],2)
        tv = sum(abs(a[0]-b[0]) for a,b in zip(p,q))/2
        assert tv == (r-1)/(r+1)
        assert (1+tv)**2 == r*r*(1-tv)**2
        equality_count += 1
print("symbolic determinant networks",len(trop_inputs)+1,"positive coefficient groups",nnz,
      "positive-normal faces",faces,"ray source checks",ray_checks,"varying tilt profiles",distinct_profiles)
print("coefficient interior kernels",inside_count,"sharp TV equality networks",equality_count)
