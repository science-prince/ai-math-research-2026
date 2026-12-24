"""Exact, independent replay for MO 125374's zero-field flat spline gap.

Standard library only, no files or network required.
Two constructions: acceleration projection (Thomas) and independent
velocity-based Hermite matching (dense exact elimination on random cases).
"""
from fractions import Fraction as Q
from math import isqrt
from random import Random
from sys import version

def dot(a, b):
    return sum((u * v for u, v in zip(a, b, strict=True)), Q(0))

def dense(mat, rhs):
    n = len(rhs)
    if n == 0:
        return []
    aug = [[*map(Q,row), Q(y)] for row,y in zip(mat,rhs,strict=True)]
    for i in range(n):
        p = next(k for k in range(i, n) if aug[k][i])
        aug[i], aug[p] = aug[p], aug[i]
        lead = aug[i][i]
        aug[i] = [q / lead for q in aug[i]]
        for j in range(n):
            if j != i and aug[j][i]:
                w = aug[j][i]
                aug[j] = [x - w*y for x,y in zip(aug[j], aug[i],strict=True)]
    return [row[-1] for row in aug]

def thomas(diag, rhs):
    # All entries on the two neighboring diagonals are 1.
    n = len(rhs)
    d = list(map(Q, diag))
    b = list(map(Q, rhs))
    for i in range(1, n):
        d[i] -= 1/d[i-1]
        b[i] -= b[i-1]/d[i-1]
    if not n:
        return []
    x = [Q(0)]*n
    x[-1] = b[-1]/d[-1]
    for i in reversed(range(n-1)):
        x[i] = (b[i]-x[i+1])/d[i]
    return x

def inverse_mass(a):
    n = len(a)-1
    return thomas([2]+[4]*(n-1)+[2], [6*q for q in a])

def mass_times(a):
    n = len(a)-1
    return [(2*a[0]+a[1])/6] + [
        (a[i-1]+4*a[i]+a[i+1])/6 for i in range(1,n)
    ] + [(a[n-1]+2*a[n])/6]

def grid_from_a(a, x0=Q(0), v0=Q(0)):
    h = Q(1,len(a)-1)
    xs = [Q(x0), x0+h*v0]
    v = Q(v0)
    for q in a[1:-1]:
        v += h*q
        xs.append(xs[-1]+h*v)
    return xs, v

def acceleration_projection(a, xs, v0, vn):
    n = len(xs)-1
    h = Q(1,n)
    coeff = inverse_mass(a)
    assert mass_times(coeff) == a
    x, v = xs[0], v0
    integ = Q(0)
    for i,(p,q) in enumerate(zip(coeff,coeff[1:]),1):
        x += h*v + h*h*(2*p+q)/6
        v += h*(p+q)/2
        integ += h*(p*p+p*q+q*q)/3
        assert x == xs[i]
    assert v == vn
    assert integ == h*dot(a,coeff)
    return integ,coeff

def hermite_velocity(xs, v0, vn, use_dense):
    n = len(xs)-1
    h = Q(1,n)
    slopes = [(q-p)/h for p,q in zip(xs,xs[1:])]
    rhs = [3*(slopes[i]+slopes[i+1]) for i in range(n-1)]
    rhs[0] -= v0
    rhs[-1] -= vn
    if use_dense:
        coeff = [[4 if i==j else int(abs(i-j)==1) for j in range(n-1)]
                 for i in range(n-1)]
        vs = dense(coeff,rhs)
    else:
        vs = thomas([4]*(n-1),rhs)
    vel = [v0,*vs,vn]
    energy = Q(0)
    acc = []
    for i,(x,y) in enumerate(zip(xs,xs[1:])):
        displacement = y-x
        c = 3*displacement-h*(2*vel[i]+vel[i+1])
        d = -2*displacement+h*(vel[i]+vel[i+1])
        start_a = 2*c/(h*h)
        end_a = (2*c+6*d)/(h*h)
        if i:
            assert acc[-1]==start_a
        else:
            acc.append(start_a)
        acc.append(end_a)
        energy += (4*c*c+12*c*d+12*d*d)/(h*h*h)
    return energy,acc

def compare(a, *, x0=Q(0), v0=Q(0), use_dense=True):
    n = len(a)-1
    assert a[0] == a[-1] == 0 and n >= 2
    h = Q(1,n)
    x,vn = grid_from_a(a,x0,v0)
    assert v0==(x[1]-x[0])/h and vn==(x[-1]-x[-2])/h
    assert a[1:-1] == [(x[i+1]-2*x[i]+x[i-1])/h**2 for i in range(1,n)]
    energy,coeff = acceleration_projection(a,x,v0,vn)
    direct,alt_coeff = hermite_velocity(x,v0,vn,use_dense)
    assert energy == direct and coeff == alt_coeff
    energy_discrete = h*dot(a,a)
    gap = energy-energy_discrete
    jumps = sum(((q-p)**2 for p,q in zip(a,a[1:])), Q(0))
    assert h*jumps/6 <= gap <= h*jumps
    assert h*h*energy_discrete/6 <= gap
    defect = [n1-n2 for n1,n2 in zip(a,mass_times(a),strict=True)]
    u = inverse_mass(defect)
    assert gap == h*(jumps/6+dot(defect,u))
    return energy_discrete,gap

def random_vectors():
    rng = Random(125374)
    count = 0
    for n in range(2,24):
        basis = [[Q(int(i==j)) for j in range(1,n)] for i in range(1,n)]
        patterns = basis+[[Q(rng.randrange(-40,41),rng.randrange(1,16))
                          for _ in range(n-1)] for _ in range(10)]
        for pattern in patterns:
            compare([Q(0),*pattern,Q(0)],x0=Q(rng.randrange(-30,31),7),
                    v0=Q(rng.randrange(-18,19),5))
            count += 1
    return count

def profile(n, levels):
    m = n//3
    knots = [1,m,2*m,n-1]
    assert n % 3 == 0 and m >= 2
    a = [Q(0)]*(n+1)
    for i,j,c,d in zip(knots,knots[1:],levels,levels[1:]):
        for k in range(i,j+1):
            a[k] = Q(c) + Q(k-i,j-i)*(d-c)
    return a

def fractional_display(q):
    return f"{float(q):.12g}"

def boundary_replay():
    den = 10**65
    lo = Q(isqrt(3*den*den), den)
    hi = lo+Q(1,den)
    assert lo*lo < 3 < hi*hi
    lo,hi = (lo-1)/2,(hi-1)/2
    for n in (3, 6, 12, 18, 24, 36, 48, 72, 96, 144, 216, 384):
        left = [Q(-1),Q(1)] + [Q(0)]*(n-1)
        right = list(reversed(left))
        z = inverse_mass(left)
        finite = Q(1,6) + dot(left,z)/36
        err = Q(1,4)*Q(1,3)**(n-1)
        assert lo-err <= finite <= hi+err
        assert abs(dot(right,z)) <= 24*Q(5,6)**(n-2)
        if n in (6,24,96):
            print("boundary n",n,"coefficient",fractional_display(finite))
    print("boundary replay 12 exact solutions; limit enclosed between",
          fractional_display(lo),"and",fractional_display(hi))
    last = None
    for n in (12,48,192,768):
        a = profile(n,[2,0,1,-3])
        _,gap = compare(a,use_dense=False)
        ratio = gap*n/13
        error = max(abs(ratio-lo),abs(ratio-hi))
        if last is not None:
            assert error < last
        last = error
        print("critical endpoint n",n,"D/(h*endpoint_sq)",
              fractional_display(ratio))

def rounded_lift(n,k):
    a0 = profile(n,[0,k,-k,0])
    x0,vn0 = grid_from_a(a0)
    assert vn0==0
    m=n//3
    targets = tuple(round(x0[i]) for i in (m,2*m,n))
    bb = [profile(n,[int(i==j) for j in range(4)]) for i in range(4)]
    columns = []
    for a in bb:
        x,vn = grid_from_a(a)
        columns.append([x[m],x[2*m],x[n],vn])
    levels = dense(list(zip(*columns)), [*targets,0])
    a = profile(n,levels)
    x,vn = grid_from_a(a)
    assert x[0]==x[1]==vn==0 and x[n]==x[n-1]
    assert [x[m],x[2*m],x[n]]==list(map(Q,targets))
    assert max(abs(s-t) for s,t in zip(x,x[1:])) < Q(1,4)
    assert all(a[i+1]-2*a[i]+a[i-1]==0
               for i in range(2,n-1) if i not in (m,2*m))
    return a, targets[-1]

def ideal_asymptotic():
    # This is the unrounded reference, not the fixed circle-knot examples.
    # The endpoint-free leading coefficient is isolated before rounding changes it.
    previous = None
    for n in (12,48,192,768,1536):
        k = Q(n,8)
        a = profile(n,[0,k,-k,0])
        f,d = compare(a,use_dense=False)
        ratio = d*n*n/(k*k)
        assert ratio > 3
        if previous is not None:
            assert ratio < previous
        previous = ratio
        print("ideal normalized coefficient n",n,fractional_display(ratio))
    assert previous < Q(301,100)

def high_windings():
    for kind in ("N^.75", "cN"):
        for t in (2,3,4,5):
            n=3*t**4
            k=Q(t**3) if kind=="N^.75" else Q(n,8)
            a,winding=rounded_lift(n,k)
            f,d=compare(a,use_dense=False)
            assert f < Q(n*n,16) and d < Q(n*n,16)
            # Distinct-lift interpolation energy >= (3N/4)^2 because v0=0.
            assert f+d < Q(9*n*n,16)
            print("winding",kind,"n",n,"w",winding,
                  "F_N",fractional_display(f),"gap",fractional_display(d),
                  "gap*N^2/K^2",fractional_display(d*n*n/(k*k)))

if __name__=="__main__":
    print("Python",version.split()[0])
    print("exact random/basis fixtures",random_vectors())
    boundary_replay()
    ideal_asymptotic()
    high_windings()
    print("All exact checks passed.")
