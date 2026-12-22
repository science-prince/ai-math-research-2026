#!/usr/bin/env python3
"""Exact pure-Python checks, independent of Lean. No sampled Gaussian claim."""
from fractions import Fraction as F
from itertools import product
from random import Random


def mat(a):
    return tuple(tuple(F(x) for x in row) for row in a)


def diag(d):
    return tuple(tuple(x if i == j else F(0) for j in range(len(d)))
                 for i, x in enumerate(d))


def eye(n):
    return diag([F(1)] * n)


def transpose(a):
    return tuple(zip(*a))


def mm(a, b):
    bt = transpose(b)
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in bt)
                 for row in a)


def mul(*aa):
    a, *tail = aa
    for b in tail:
        a = mm(a,b)
    return a


def add(a,b):
    return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(a,b))


def scale(c,a):
    return tuple(tuple(c*x for x in row) for row in a)


def sub(a,b):
    return add(a,scale(-1,b))


def inv(a):
    n = len(a)
    work = [list(row + ir) for row,ir in zip(a,eye(n))]
    for j in range(n):
        pivot = next(i for i in range(j,n) if work[i][j])
        work[j],work[pivot] = work[pivot],work[j]
        c = work[j][j]
        work[j] = [t/c for t in work[j]]
        for i in range(n):
            if i != j and work[i][j]:
                c = work[i][j]
                work[i] = [x-c*y for x,y in zip(work[i],work[j])]
    return tuple(tuple(r[n:]) for r in work)


def quad(a,u):
    col = tuple((t,) for t in u)
    return mul(transpose(col), a, col)[0][0]


def mean(items):
    return scale(F(1,len(items)),sum_matrices(items))


def sum_matrices(items):
    first,*tail = items
    for other in tail:
        first = add(first,other)
    return first


def max_row(a):
    return max(sum(abs(t) for t in row) for row in a)


rng = Random(146164)
nmat = events = zero_events = forms = 0
for n in range(1,5):
    for trial in range(6):
        Z = mat([[F(rng.randint(-4,4), 5+i)
                  for j in range(n)] for i in range(n)])
        B = add(eye(n),mm(transpose(Z), Z))
        P = inv(B)
        assert mm(B,P) == eye(n)
        p0 = 1/max_row(B)
        p = [P[i][i] for i in range(n)]
        assert all(p0 <= t <= 1 for t in p)
        Q = sub(P, diag(p))
        lmb = F(trial+1,7)
        lag = [F(rng.randint(-3,3),20*n) for _ in range(n)]
        u = [sum(x*y for x,y in zip(row,lag)) for row in P]
        # Four kinds of comparison vector, including the actual lag-derived u.
        vs = [u,[F(1)]*n,[F((-1)**i,i+1) for i in range(n)]]
        vs += [[F(i==j) for i in range(n)] for j in range(n)]
        # Includes zero pilot power. No covariance formula divides by it.
        symbols = (F(0),F(1,3+trial),F(4,3))
        Ts = [x*x for x in symbols]
        gds = [[1/(pi+t/lmb) for t in Ts] for pi in p]
        m = [sum(gg)/len(gg) for gg in gds]
        msecond = [sum(x*x for x in gg)/len(gg) for gg in gds]
        mw = sum(1/(p0+t/lmb) for t in Ts)/len(Ts)
        m2 = max(msecond)
        M = diag(m)
        qm2 = mul(Q,M,Q)
        residual_diag = diag([(msecond[i]-m[i]**2)*qm2[i][i]
                              for i in range(n)])
        Qb = max_row(Q)
        estimate = m2*m2*(Qb**3+(8*mw+2/p0)*Qb**4)
        full, pq, triple, quart, last = [], [], [], [], []
        for inds in product(range(len(Ts)), repeat=n):
            powers = [Ts[j] for j in inds]
            Pactual = inv(add(P,diag([t/lmb for t in powers])))
            G = diag([gds[i][j] for i,j in enumerate(inds)])
            X = diag([symbols[j] for j in inds])
            gain = mul(X,inv(add(mul(X,B,X),scale(lmb,eye(n)))),X)
            assert quad(sub(P,gain),lag) == quad(Pactual,u)
            if 0 in inds:
                zero_events += 1
            v1 = mul(G,Q,G)
            v2 = mul(G,Q,G,Q,G)
            v3 = mul(G,Q,G,Q,G,Q,G)
            v4 = mul(G,Q,G,Q,Pactual,Q,G,Q,G)
            assert Pactual == add(sub(add(sub(G,v1),v2),v3),v4)
            full.append(Pactual)
            pq.append(v1)
            triple.append(v2)
            quart.append(v3)
            last.append(v4)
            events += 1
        assert mean(pq) == mul(M,Q,M)
        expected3 = add(mul(M,Q,M,Q,M),residual_diag)
        assert mean(triple) == expected3
        E = sub(mean(full), add(sub(M,mul(M,Q,M)),expected3))
        assert E == sub(mean(last),mean(quart))
        for v in vs:
            vv = sum(t*t for t in v)
            assert abs(quad(mean(quart),v)) <= m2*m2*Qb**3*vv
            assert 0 <= quad(mean(last),v) <= m2*m2*(8*mw+2/p0)*Qb**4*vv
            assert abs(quad(E,v)) <= estimate*vv
            forms += 1
        nmat += 1
print("exact risk/resolvent product matrices",nmat,"pilot events",events,
      "with zero power",zero_events,"remainder form checks",forms)

# Independent MA(1) finite-window Green checks, plus the exact partial sum
# remainder for the infinite off-diagonal coefficient.
fixtures = gchecks = sums = 0
for q in (F(1,10), F(1,4), F(1,2), F(2,3), F(4,5), F(9,10)):
    s, a, delta = q*q, q/(1+q*q), (1-q*q)/(1+q*q)
    assert 1-a*q == 1/(1+s)
    def g(i,j):
        return (q**abs(i-j)-q**(i+j))/delta
    for i,j in product(range(1,25),repeat=2):
        assert g(0,j) == 0
        assert g(i,j)-a*(g(i-1,j)+g(i+1,j)) == (i==j)
        assert a*g(i,1) == q**i
        gchecks += 1
    # Complete sum over j>i for all i<=m, independent direct numerator
    # from a finite triangle plus the geometric j>m strip.
    exact = 2*s*s/(1-s)**3
    for m in (1, 2, 8, 20):
        direct = 2*sum(q**(i+j)*g(i,j) for j in range(2,m+1)
                       for i in range(1,j))
        strip = 2*s**(m+1)*sum(1-s**i for i in range(1,m+1))/(delta*(1-s))
        far = (2*s/(delta*(1-s)) *
               (s**(m+1)/(1-s)-s**(2*(m+1))/(1-s*s)))
        assert direct+strip+far == exact
        assert far > 0
        sums += 1
    if q == F(1,2):
        assert exact == F(8,27)
        assert s/(1-s) == F(1,3)
    fixtures += 1
print("MA(1) rational q values",fixtures,"Green equations",gchecks,
      "split infinite coefficient sums",sums,"q=1/2 exact coefficient",-F(8,27))

# Exact rational integral comparisons for the deterministic uniform-power
# Stieltjes example H_p(lambda)=lambda*log((1+lambda*p)/(lambda*p)).
# We only verify the elementary bracketing of the small log(1+lambda*p)
# remainder using its alternating power series, never a fit.
uniform = 0
for p in (F(1,5),F(2,3),F(1),F(7,3),F(3)):
    for d in range(10,81):
        la = F(1,2**d)
        z = la*p
        corr2, corr3 = z-z*z/2, z-z*z/2+z*z*z/3
        assert 0 < corr2 < corr3 < z
        assert la*corr3 <= p*la*la
        uniform += 1
print("uniform-power log remainder rational brackets",uniform)
