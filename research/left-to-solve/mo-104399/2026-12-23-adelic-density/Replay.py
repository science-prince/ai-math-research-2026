#!/usr/bin/env python3
from math import comb, factorial
from random import Random

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)


def vp(a, p):
    assert a != 0
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v


def vf(k, p):
    v = 0
    while k:
        k //= p
        v += k
    return v


def pq_until(nmax):
    # Companion recurrence of the Laguerre/J-fraction coefficients.
    older, this = (0, 1), (1, 2)
    yield older
    if nmax:
        yield this
    for n in range(1, nmax):
        older, this = this, tuple(2*(n+1)*b-n*n*a for a, b in zip(older, this))
        yield this


def coeff(n, m):
    return sum(factorial(j)*comb(n,j)**2 * (-1)**(m-j)*factorial(m-j)
               for j in range(min(m,n)+1))


def qmod(n, p, e, sign=1, shifted=False):
    # Independent direct binomial sum. Factorial cut is exact modulo p**e.
    m = p**e
    f, s, k = 1, 0, 0
    while f:
        a = n+k if shifted else n
        if not shifted and k > n:
            break
        s = (s + f * (comb(a,k)**2) * (-1 if sign < 0 and k % 2 else 1)) % m
        k += 1
        f = f*k % m
    return s


def chi(n, p, e):
    return qmod(n,p,e,sign=-1,shifted=True)


def times_linear(v, a, h):
    w = [0]*(len(v)+1)
    for i,c in enumerate(v):
        w[i] += c*a
        w[i+1] += c*h
    return w


def square(v):
    w = [0]*(2*len(v)-1)
    for i,a in enumerate(v):
        for j,b in enumerate(v):
            w[i+j] += a*b
    return w


def disk_poly(p, a, e, depth):
    # Verified finite reduction of sum ((a+p**depth X)_k)^2/k!.
    # Only used with positive slope: depth>=2 or odd p.
    assert p >= 3 or depth >= 2
    m = p**e
    if depth == 1:
        K = (e+2)*p*(p-1)//(p-2) + 2
    else:
        K = p*(e+2)
    ans, v = [0]*(2*K-1), [1]
    for k in range(K):
        f = factorial(k)
        c = p**vf(k,p)
        unitinv = pow(f//c, -1, m)
        for i,b in enumerate(square(v)):
            assert b % c == 0
            ans[i] = (ans[i] + (b//c)*unitinv) % m
        v = times_linear(v,a-k,p**depth)
    while len(ans) > 1 and ans[-1] == 0:
        ans.pop()
    return ans


def peval(cs, x, m):
    y = 0
    for c in reversed(cs):
        y = (y*x+c) % m
    return y


def main():
    pq = list(pq_until(600))
    ns, cs, det = 0, 0, 0
    for n in range(66):
        p_n, q_n = pq[n]
        assert q_n == sum(factorial(j)*comb(n,j)**2 for j in range(n+1))
        assert p_n == sum(coeff(n,m) for m in range(n))
        for m in range(n,2*n+13):
            expected = 0 if m < 2*n else (-1)**m*factorial(m-n)**2//factorial(m-2*n)
            assert coeff(n,m) == expected
            cs += 1
        if n:
            p_old,q_old = pq[n-1]
            assert p_n*q_old-p_old*q_n == factorial(n-1)**2
            det += 1
        ns += 1
    print(f"Padé: {ns} numerator/denominator pairs, {cs} formal coefficients, {det} determinants")

    tables, rr, lr = 0, 0, 0
    for p in PRIMES:
        for e in (1,2):
            m = p**e
            older,this = 1,2
            zeros = []
            for n in range(m):
                exact = qmod(n,p,e)
                assert older % m == exact
                tables += 1
                if not exact:
                    zeros.append(n)
                older,this = this,(2*(n+2)*this-(n+1)**2*older)%m
            if (p,e) in {(2,2),(3,1),(5,1),(7,1),(7,2),(11,1),(11,2),(13,1),
                         (23,1),(41,1),(43,1)}:
                expected = {(7,1):[2],(7,2):[16],(11,1):[4,7],(11,2):[7,103]}.get((p,e),[])
                assert zeros == expected
                print(f"q(n)=0 modulo {m} precisely in these residue classes: {zeros}")
        for e in range(1,6):
            m = p**e
            rs = Random(12345+p*101+e)
            s = chi(0,p,e)
            for _ in range(32):
                a = rs.randrange(100,20000)
                b = a + m*rs.randrange(1,99)
                assert qmod(a,p,e) == qmod(b,p,e)
                assert chi(a,p,e) == chi(b,p,e)
                assert chi(m*a,p,e) == s
                rr += 1
            for n in (0,1,2,5,7,11,20,37,59,99,211,300,443,600):
                p_n,q_n = pq[n]
                eta = vf(n,p)
                if 2*eta < e:
                    u = factorial(n)//p**eta
                    target = p**(2*eta)*u*u*chi(n,p,e-2*eta)
                else:
                    target = 0
                assert (q_n*s-p_n-target)%m == 0
                lr += 1
    print(f"Residue tables: {tables}; congruence pairs: {rr}; modular Padé remainders: {lr}")

    gs = 0
    for p in (2,3,5,7,11):
        for depth in ([2] if p == 2 else [1,2]):
            h = p**depth
            for a in sorted({0,1,p-1,p,h-1}):
                v = [1]
                for k in range(56):
                    bound = 2*sum(k//(p**j) for j in range(1,depth+1))-vf(k,p)
                    ex = min(vp(c,p) for c in square(v) if c)-vf(k,p)
                    assert ex >= bound >= 0
                    gs += 1
                    v = times_linear(v,a-k,h)
    print(f"Direct squared-polynomial Gauss valuation fixtures: {gs}")

    for p,a in ((7,2),(11,4),(11,7)):
        cs2 = disk_poly(p,a,2,1)
        assert cs2 == {(7,2):[7,21],(11,4):[88,44],(11,7):[0,66]}[(p,a)]
        assert len(cs2) == 2 and cs2[0]%p == 0 and cs2[1]%p == 0
        assert cs2[1]%(p*p) != 0
        out = [a]
        for e in range(2,9):
            candidates = [a0+d*p**(e-1) for a0 in out for d in range(p)]
            out = [n for n in candidates if qmod(n,p,e) == 0]
            assert len(out) == 1
            for n in candidates:
                if e == 2:
                    assert qmod(n,p,e) == peval(cs2,(n-a)//p,p**e)
        cs5 = disk_poly(p,a,5,1)
        n0 = out[0] % (p**5)
        assert peval(cs5,(n0-a)//p,p**5) == 0
        for d in range(p):
            n = n0+d*p**4
            assert qmod(n,p,5) == peval(cs5,(n-a)//p,p**5)
        assert out[0] == {(7,2):5305148,(11,4):114417098,(11,7):169962415}[(p,a)]
        print(f"Simple root seed p={p}, a={a}: q(a+p*x) mod p² coeffs {cs2}; root mod p^8: {out[0]}")

    exact = 0
    for p in PRIMES:
        sp = chi(0,p,5)
        if not sp:
            continue
        v = vp(sp,p)
        for t in range(1,8):
            n = t*p**(v+1)
            if n > 600:
                break
            p_n,q_n = pq[n]
            m = p**(2*vf(n,p)+v+1)
            residue = (q_n*chi(0,p,2*vf(n,p)+v+1)-p_n) % m
            assert residue and vp(residue,p) == 2*vf(n,p)+v
            assert q_n % p == 1
            exact += 1
    print(f"Exact lifted valuation (known low v_p(s_p)) fixtures: {exact}")


if __name__ == '__main__':
    main()
