"""Independent exact rational fixtures, not a verifier of the analytic asymptotic."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, prod


def rising(a, m):
    return prod((a + j for j in range(m)), start=F(1))


def det(a):
    z = F(1)
    mat = [[F(x) for x in row] for row in a]
    for i in range(len(a)):
        selected = next((j for j in range(i, len(a)) if mat[j][i]), None)
        if selected is None:
            return F(0)
        if selected != i:
            mat[i], mat[selected] = mat[selected], mat[i]
            z = -z
        p = mat[i][i]
        z *= p
        for j in range(i + 1, len(a)):
            q = mat[j][i] / p
            for k in range(i + 1, len(a)):
                mat[j][k] -= q * mat[i][k]
            mat[j][i] = 0
    return z


def solve(a, b):
    m = [[F(x) for x in row] + [F(y)] for row, y in zip(a, b)]
    n = len(b)
    for k in range(n):
        p = next(i for i in range(k, n) if m[i][k])
        m[k], m[p] = m[p], m[k]
        pivot = m[k][k]
        m[k] = [t/pivot for t in m[k]]
        for i in range(n):
            if i != k:
                q = m[i][k]
                m[i] = [t-q*u for t, u in zip(m[i], m[k])]
    return [a[-1] for a in m]


def covariance_ok(B, r):
    C = [[1] + list(r)] + [[r[i]] + list(row) for i, row in enumerate(B)]
    for count in range(1, len(C)+1):
        for inds in combinations(range(len(C)), count):
            assert det([[C[i][j] for j in inds] for i in inds]) >= 0


def direct_paths(B, r, alpha, k):
    m, n = k+1, len(r)
    gamma = [rising(alpha, j) for j in range(m+1)]
    out = F(0)
    for seq in product(range(n), repeat=m):
        b = r[seq[0]]*r[seq[-1]]
        for i, j in zip(seq, seq[1:]):
            b *= B[i][j]
        for i in range(n):
            b *= gamma[seq.count(i)]
        out += b
    return out


def exact_pilot_moments(B, r, alpha, max_k):
    # Independent interpolation of E[T^j] on rational test nodes;
    # matrix powers are evaluated at nodes, not expanded into paths.
    nodes = range(max_k+2)
    w = solve([[x**j for x in nodes] for j in nodes],
              [rising(alpha, j) for j in nodes])
    for j in nodes:
        assert sum(weight*x**j for x, weight in zip(nodes,w)) == rising(alpha,j)
    n = len(r)
    out = [F(0) for _ in range(max_k+1)]
    for t in product(nodes, repeat=n):
        ws = prod(w[i] for i in t)
        if ws == 0:
            continue
        y = list(r)
        for j in range(max_k+1):
            out[j] += ws * sum(r[i]*t[i]*y[i] for i in range(n))
            y = [sum(B[i][h]*t[h]*y[h] for h in range(n)) for i in range(n)]
    return out, len(nodes)**n


def equicorrelation(n, rho):
    return [[F(1) if i == j else F(rho) for j in range(n)] for i in range(n)]


def Cpart(B, r, shape):
    return sum(r[i]**2*prod(1/(1-B[i][j]**2)**shape for j in range(len(r)) if j != i)
               for i in range(len(r))) / factorial(shape-1)


Bmid = [[F(1),-F(1,3), F(1,5)],[-F(1,3),F(1),F(1,2)],[F(1,5),F(1,2),F(1)]]
rn2 = [F(1,3),F(1,4)]
rn3 = [F(1,3),-F(1,3),F(0)]
cases = [
    (equicorrelation(1,0),[F(2,5)]),
    (equicorrelation(2,0),rn2),
    (equicorrelation(2,F(1,2)),rn2),
    (equicorrelation(2,-F(1,2)),rn2),
    (equicorrelation(2,F(3,4)),[F(1,3),F(1,3)]),
    (equicorrelation(3,F(1,3)),[F(1,3),F(1,4),-F(1,5)]),
    (equicorrelation(3,-F(1,2)),rn3),  # rank two, zero third signal
    (Bmid,[F(1,4),F(1,6),-F(1,5)]),
    (equicorrelation(2,1),[F(1,3),F(1,3)]),  # exactly parallel exception
]
moment_checks = interp_nodes = paths = 0
for B, r in cases:
    covariance_ok(B,r)
    for shape in (F(1,2),F(1),F(3,2),F(2)):
        ks = 6
        moments, count = exact_pilot_moments(B,r,shape,ks)
        interp_nodes += count
        for k,v in enumerate(moments):
            assert direct_paths(B,r,shape,k) == v
            paths += len(r)**(k+1)
            if all(x==1 for row in B for x in row):
                assert v == r[0]**2 * rising(len(r)*shape,k+1)
            if all(B[i][j]==(i==j) for i in range(len(B)) for j in range(len(B))):
                assert v == sum(x*x for x in r) * rising(shape,k+1)
            moment_checks += 1
print("gamma moment checks",moment_checks,"tensor nodes",interp_nodes,"direct paths",paths)


def dirichlet_mixed(exponents, shape):
    # Descending conditional Beta integrals: stick distances of
    # independent Beta(alpha, remaining*alpha) variables.
    n, out = len(exponents), F(1)
    for i, e in enumerate(exponents[:-1]):
        rem = sum(exponents[i+1:])
        out *= rising(shape,e)*rising((n-i-1)*shape,rem)/rising((n-i)*shape,e+rem)
    return out


mixed = 0
for n in range(2,5):
    for shape in (F(1,2),F(1),F(2),F(3)):
        for exps in product(range(5), repeat=n):
            assert dirichlet_mixed(exps,shape)*rising(n*shape,sum(exps)) == prod(
                rising(shape,j) for j in exps)
            mixed += 1
assert Cpart(cases[2][0],rn2,1)==Cpart(cases[3][0],rn2,1)==F(25,108)
assert Cpart(cases[6][0],rn3,2)==F(512,729)
print("dirichlet mixed moments",mixed,"sample C alpha=1",F(25,108),
      "singular rank-two C alpha=2",F(512,729))


def bracket(B, r, i, offsets):
    n = len(r)
    x = [F(1) if j == i else offsets[j] for j in range(n)]
    scale = sum(v*v for v in x)
    p = [v*v/scale for v in x]
    A = [[x[j]*x[k]*B[j][k]/scale for k in range(n)] for j in range(n)]
    t = 1-p[i]
    assert 0<t<F(1,8)
    a = sum((1-abs(B[i][j])**2)*p[j] for j in range(n) if j!=i)
    lam0 = 1-a
    lo, hi = lam0-5*t*t, lam0+5*t*t
    assert lo>t
    assert sum(A[j][j] for j in range(n))==1
    trace_sq = sum(A[j][k]*A[k][j] for j in range(n) for k in range(n))
    assert 1-trace_sq==2*sum(p[j]*p[k]*(1-B[j][k]**2)
                            for j in range(n) for k in range(j+1,n))>0
    def ch(lam):
        return det([[int(j==k)*lam-A[j][k] for k in range(n)] for j in range(n)])
    assert ch(lo)<=0<=ch(hi)
    # Exact approximate eigenvector at analytical central lambda:
    # tested independently from the characteristic determinant.
    pidx = [j for j in range(n) if j!=i]
    y = solve([[int(j==k)*lam0-A[j][k] for k in pidx] for j in pidx],
              [A[j][i] for j in pidx])
    weight = (r[i]*x[i]+sum(r[j]*x[j]*u for j,u in zip(pidx,y)))**2/(
        scale*(1+sum(u*u for u in y)))
    assert abs(weight-r[i]**2)<=12*t*sum(u*u for u in r)
    assert 0<=1/lam0-1-a<=2*t*t


brackets = 0
extra = (equicorrelation(4,-F(1,4)),[F(1,4),-F(1,6),F(1,5),F(0)])
for B,r in cases[1:-1]+[extra]:
    covariance_ok(B,r)
    for i in range(len(r)):
        for d in (16,32,64,128,256,512):
            for offs in product((0,1,3),repeat=len(r)-1):
                if not any(offs):
                    continue
                it=iter(offs)
                bracket(B,r,i,[F(0) if i==j else F(next(it),d) for j in range(len(r))])
                brackets += 1
print("exact Schur/trace/projection vertex fixtures",brackets)


def sparse_signed_replay(points, weights, s, N):
    target = 1-s*sum(w/(1+s*x) for x,w in zip(points,weights))
    mu = [sum(w*x**k for x,w in zip(points,weights)) for k in range(N+1)]
    terms = [1]
    pn=F(1)
    errors=[]
    for k in range(N+1):
        ek=target-pn
        expected=s**(k+1)*sum(w*x**k/(1+s*x) for x,w in zip(points,weights))
        assert ek==(-1)**(k+1)*expected
        assert abs(ek)<=s**(k+1)*mu[k]
        errors.append(expected)
        pn += (-1)**(k+1)*mu[k]*s**(k+1)
        terms.append(pn)
    for a,b,c in zip(errors,errors[1:],errors[2:]):
        assert b*b<=a*c
    return len(errors)


scalar_checks=0
for z in (F(0),F(1,3),F(3,2)):
    for s in (F(1,20),F(1,2),F(2),F(5)):
        for dx in (F(1,2),F(2,3),F(2)):
            for w in ([F(1,2),F(1,4),F(1,4)],[F(0),F(2,3),F(1,3)]):
                scalar_checks+=sparse_signed_replay([z,z+dx,z+2*dx],w,s,18)
gamma_ibp=0
for a in (F(1,2),F(1),F(3,2),F(10),F(101,2)):
    for j in range(32):
        assert rising(a,j+1)-a*rising(a,j)==j*rising(a,j)
        gamma_ibp+=1
print("signed Stieltjes remainders and log-convex error fixtures",scalar_checks,
      "gamma polynomial IBP",gamma_ibp)


def binary_run_moment_norm(m, rho, r):
    # Independent exact alternating run count; compute via one integer
    # numerator so high-order diagnostics are reproducible exactly.
    u,v=rho.numerator,rho.denominator
    D=r[0].denominator*r[1].denominator
    a,b=int(r[0]*D),int(r[1]*D)
    fa=[factorial(j) for j in range(m+1)]
    cs=[u**j*v**(m-1-j) for j in range(m)]
    num=(a*a+b*b)*cs[0]*fa[m]
    for p in range(1,m):
        q=m-p
        z=0
        for j in range(1,min(q,p-1)+1):
            z+=a*a*comb(p-1,j)*comb(q-1,j-1)*cs[2*j]
        for j in range(1,min(p,q-1)+1):
            z+=b*b*comb(q-1,j)*comb(p-1,j-1)*cs[2*j]
        for j in range(min(p,q)):
            z+=2*a*b*comb(p-1,j)*comb(q-1,j)*cs[2*j+1]
        num+=fa[p]*fa[q]*z
    return F(num, D*D*fa[m]*v**(m-1))


for rho in (F(1,2),-F(1,2),F(1)):
    r = rn2 if rho!=1 else [F(1,3),F(1,3)]
    for m in range(1,11):
        assert binary_run_moment_norm(m,rho,r)==direct_paths(equicorrelation(2,rho),
                                                                r,F(1),m-1)/factorial(m)

def trunc_decimal(fr, k=12):
    a=fr.numerator*10**k//fr.denominator
    return f"{a//10**k}.{a%10**k:0{k}}"

for m in (16,32,64,128,256,512):
    plus=binary_run_moment_norm(m,F(1,2),rn2)
    minus=binary_run_moment_norm(m,-F(1,2),rn2)
    assert minus<plus
    print("two-pilot exact moment / m! (rounded down)",m,trunc_decimal(plus),
          trunc_decimal(minus))
print("theorem reference C =",F(25,108),"(finite computations are not limit proofs)")
