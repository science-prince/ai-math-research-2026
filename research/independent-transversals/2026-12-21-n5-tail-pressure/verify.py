from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product

V = tuple(range(5))
edges = list(combinations(V, 2))
tri_count = 0
zero_tri_count = 0
neg_shapes = Counter()
d4_margin = F(1, 2)

for mask in range(1024):
    E = {e for i,e in enumerate(edges) if mask >> i & 1}
    def adjacent(a, b):
        return tuple(sorted((a, b))) in E
    def valid_edge(x, y):
        return x != y and adjacent(x, y)

    h = len(E)
    M = sum(not set(e).intersection(f) for e,f in combinations(E,2))
    centered_wedges = [(i,j,k) for i in V for j,k in edges
                       if valid_edge(i,j) and valid_edge(i,k)]
    W = len(centered_wedges)
    J = sum(adjacent(*sorted(set(V)-{i,j,k})) for i,j,k in centered_wedges)
    S = sum(all(valid_edge(i,j) for j in leaves)
            for i in V for leaves in combinations(V,3) if i not in leaves)
    oriented_L = sum(all(adjacent(a,b) for a,b in zip(order,order[1:]))
                     for order in permutations(V,4))
    assert oriented_L % 2 == 0
    L = oriented_L // 2
    triangles = [T for T in combinations(V,3)
                 if set(combinations(T,2)).issubset(E)]
    I4 = sum(all(i in e for e in E) for i in V)
    Q = 25*(not E)-I4
    q = Q-(20-22*h+24*M-12*L + F(50*W-56*J-28*S,3))
    if q < 0:
        neg_shapes[(h,len(triangles),q)] += 1
    if not triangles:
        zero_tri_count += 1
        assert q >= 0, (mask,E,q)
    else:
        for T in triangles:
            lm = tuple(sorted(set(V)-set(T)))
            k = sum(adjacent(v,w) for v,w in product(T,lm))
            a = int(adjacent(*lm))
            assert q/len(triangles) >= -4-2*k+6*a+F(23,3)*max(0,k-1)+22*a*(k>0), (mask,E,T,q)
            tri_count += 1

assert tri_count == 1280
assert neg_shapes == {(3,1,F(-4)):10, (4,1,F(-6)):60, (5,2,F(-2,3)):30}
print('Masks:', 1024, 'triangle-free:', zero_tri_count, 'triangle instances:', tri_count)
print('Negative-defect classifications:', dict(sorted(neg_shapes.items())))

# Check the wedge-star decomposition as a rational identity in uneven examples.
for D in range(1,7):
    rays = [F(j,D) for j in range(D+1)]
    z_options = filter(lambda z: sum(z)<=F(1,2),product(rays,repeat=4))
    for z in z_options:
        Z = range(4)
        for p in ([F(1,8)]*4, [F(1,3),F(1,7),F(1,5),F(1,9)]):
            p = {e: p[(sum(e)+e[1])%4] for e in combinations(Z,2)}
            b = {e:max(0,F(1,4)-p[e]) for e in p}
            pair_sum = sum(b[tuple(sorted(set(Z)-{j,k}))]*z[j]*z[k] for j,k in p)
            triple_sum = sum(z[j]*z[k]*z[l] for j,k,l in combinations(Z,3))
            first = sum(b[tuple(sorted(set(Z)-{j,k}))]*z[j]*z[k]
                        *(1-2*sum(z)+2*z[j]+2*z[k]) for j,k in p)
            second = sum(2*z[j]*z[k]*z[l]*(sum(b[tuple(sorted((v,m)))] for v in (j,k,l))-F(1,4))
                         for j,k,l in combinations(Z,3) for m in set(Z)-{j,k,l})
            assert pair_sum-triple_sum/2 == first+second

for u in (F(0),F(1,9),F(1,4),F(9,28),F(1,3),F(3,2),F(2),F(3)):
    for p in (F(0),F(1,7),F(1,4),F(1,3),F(1,2)):
        k = 6*p+F(56,3)*max(F(0),F(1,4)-p)*u
        assert k >= min(F(3,2),F(14,3)*u)
        if u>=F(3,2):
            assert 6*F(3,4)+u-7+k >= d4_margin
print('Exact rational decomposition samples and scalar threshold passed.')

# Sharpness checks for the scalar planes and all breakpoint positions.
def scalar(u,x,y,p):
    return (4+u/3-F(22,3)*(x+y)+F(23,3)*x*y
            +6*p+F(56,3)*u*max(0,F(1,4)-p)+22*max(0,p-(1-x)/2))
assert scalar(F(2,3),F(1),F(0),F(0)) == 0
assert scalar(F(2,3),F(7,12),F(7,12),F(5,24)) == F(19,432)
samples = 0
for u in (F(2,3),F(7,10),F(6,8),F(6,7),F(1),F(6,5),F(6,4)):
    for m in range(61):
        x = F(m,60)
        for n in range(m+1):
            y = F(n,60)
            if x+y>(3-u)/2:
                continue
            for p in (F(0), F(1,8), F(1,4), (1-x)/2, F(1,2)):
                ans = scalar(u,x,y,p)
                assert ans>=0
                if ans==0:
                    assert (u,x,y,p)==(F(2,3),F(1),F(0),F(0))
                samples += 1
print('Rational scalar-grid checks:',samples)
