#!/usr/bin/env python3
"""Independent fixtures for the effective n threshold, not a spectral formalization."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from heapq import heapify, heappop, heappush
from math import isqrt

def prufer(n, code):
    deg = [1]*n
    for u in code: deg[u] += 1
    leaf = [u for u in range(n) if deg[u] == 1]
    heapify(leaf)
    ed = []
    for u in code:
        v = heappop(leaf)
        ed.append((u,v))
        deg[u] -= 1
        if deg[u] == 1: heappush(leaf,u)
    ed.append(tuple(leaf))
    return ed

def laplacian(v, ed, b=None):
    a = [[0]*v for _ in range(v)]
    for i,j in ed:
        a[i][j] = a[j][i] = -1
        a[i][i] += 1
        a[j][j] += 1
    for i,x in enumerate(b or ()): a[i][i] += x
    return a

def pos(A):
    """Exact congruence elimination, with rank-two pivots for zero diagonals."""
    A = [list(row) for row in A]
    signs = 0
    while A:
        inds = range(len(A))
        i = next((i for i in inds if A[i][i]),None)
        if i is not None:
            p = A[i][i]
            signs += p > 0
            rest = [j for j in inds if j != i]
            A = [[A[r][s]-A[r][i]*A[s][i]/p for s in rest] for r in rest]
        else:
            pair = next(((i,j) for i,j in combinations(inds,2) if A[i][j]),None)
            if pair is None: break
            i,j = pair
            p = A[i][j]
            signs += 1
            rest = [r for r in inds if r not in pair]
            A = [[A[r][s]-(A[r][i]*A[s][j]+A[r][j]*A[s][i])/p for s in rest] for r in rest]
    return signs

def spd(A):
    """Scaled integer Bareiss leading-pivot test."""
    A = [list(row) for row in A]
    prev = 1
    for k in range(len(A)):
        p=A[k][k]
        if p <= 0: return False
        for i in range(k+1,len(A)):
            for j in range(k+1,len(A)):
                t=A[i][j]*p-A[i][k]*A[k][j]
                assert t%prev == 0
                A[i][j]=t//prev
        prev=p
    return True

def gt(A, m, x, filler):
    """Positive inertia of the generalized quotient plus leaf contrasts."""
    v = len(A)
    b = [i for i,h in enumerate(m) if h]
    D = [[F(a) for a in row] for row in A]
    for i in range(v):
        D[i][i] += m[i]-x
    if x != 1:
        for i in b:
            D[i][i] -= m[i]/(1-x)
        return pos(D)+(sum(m)+filler if x<1 else 0)
    for row in D: row.extend(F(0) for _ in b)
    for j,i in enumerate(b,v):
        row = [F(0)]*(v+len(b))
        D[i][j] = row[i] = F(-m[i])
        D.append(row)
    return pos(D)

def bounds(A,m,j,cap,filler=0):
    lo,hi = F(0),F(cap)
    assert gt(A,m,hi,filler)==0
    while hi-lo > F(1,2**30):
        x=(hi+lo)/2
        if gt(A,m,x,filler)>=j: lo=x
        else: hi=x
    return lo,hi

def ladder(k):
    C=10*k*k
    B=64*k*(k+1)*C**3
    out=[C]
    for _ in range(k): out.append(B*(out[-1]+2))
    return C,out

# All labeled residual trees through order 5; heterogeneous attached mass.
res_count=0
for v in range(1,6):
    codes = [()] if v==1 else product(range(v),repeat=v-2)
    for code in codes:
        ed = [] if v==1 else prufer(v,code)
        for att in product(range(4),repeat=v):
            a=sum(att)
            if not 1<=a<=3: continue
            den=4*4*(v+3)
            t=(v+a)*den-1
            A=laplacian(v,ed,att)
            assert spd([[(t if i==j else 0)-den*A[i][j] for j in range(v)] for i in range(v)])
            res_count+=1

# Exact spectra for actual very large orders via generalized quotient inertia.
rng=Random(132405)
stress=0
ineq=0
for k in range(2,6):
    C,ls=ladder(k)
    for jj in range(8):
        v=2+jj%4
        ed=prufer(v,[rng.randrange(v) for _ in range(v-2)])
        A=laplacian(v,ed)
        s=1+jj%min(k,v)
        high=set(rng.sample(list(range(v)),s))
        low=[i for i in range(v) if i not in high]
        L,H=ls[0:2]
        m=[H+rng.randrange(1,21) if i in high else rng.randrange(1,5) for i in range(v)]
        n=v+sum(m)
        e=sum(i in high and j in high for i,j in ed)
        e0=sum(i in low and j in low for i,j in ed)+sum(m[i] for i in low)
        nb=[sum(A[i][j]==-1 for j in high) for i in low]
        D=[[A[i][j] for j in low] for i in low]
        ml=[m[i] for i in low]
        j=k-s
        top_upper=sum(bounds(A,m,i,2*n)[1] for i in range(1,k+1))
        rest_lower=sum(bounds(D,ml,i,2*n,j)[0] for i in range(1,j+1))
        err=F(4*k*C*C,H)
        assert top_upper <= n+s-1-e0+e+rest_lower+err
        assert all(D[z][z]==sum(D[z][w]==-1 for w in range(len(low)))+nb[z] for z in range(len(low)))
        stress+=1
        ineq+=k+j

# Exact threshold and component gap comparisons, plus allocation constant.
nchecks=0
for k in range(2,181):
    C,ls=ladder(k)
    n=1+max(C*(ls[-1]+1),8192*k**3)
    assert n<=(256000*k**8)**(k+1)
    assert F(256*k**4,n)+F(16*k**4,n*n)<F(k,20)
    assert 8*(k-1)**2+F(k,20)<=8*k*k
    for L,H in zip(ls,ls[1:]):
        V=C*(L+1)
        W=C*(L+2)
        assert H>=4*(V+2*C+1)
        assert F(4*k*C*C,H)==F(1,16*(k+1)*W)
        assert F(8*k*k,n)<F(1,8*(k+1)*W)
        assert 1<=F(H,4*C)
        nchecks+=1

# Rational floor-root certificate for the positive star-degree gap.
q=10**8
assert F(isqrt(2*q*q),q)>F(7,5)
assert F(isqrt(3*q*q)+1,q)<F(7,4)
print("residual exact leading-minor certificates",res_count)
print("large order exact quotient stresses",stress,"top-eigenvalue brackets",ineq)
print("explicit threshold and cutoff-band arithmetic",nchecks,"values of k",179)
