from collections import Counter, defaultdict
from fractions import Fraction as F
from math import comb, fsum, log


def via_four(x):
    q, r = divmod(x, 4)
    return 6*q + (1, 2, 3, 5)[r]


def correction(x):
    return (2, 1, 0, 1)[x & 3]


def get_word(x, n):
    out = []
    for _ in range(n):
        y = via_four(x)
        out.append(2*y-3*x)
        x = y
    return tuple(out), x


def words(n, last_non_one=False):
    if n == 0:
        yield ()
    else:
        for d in ((1,) if last_non_one else (0, 1, 2)):
            for v in words(n-1, d != 1):
                yield (d, *v)


def offset(w):
    o = 0
    for i, d in enumerate(w):
        o = 3*o + (1 << i)*d
    return o


def cylinder(w):
    n = len(w)
    if n == 0:
        return 1, 0
    even_terminal = w[-1] != 1
    m = 1 << (n + even_terminal)
    return m, (((1 << n)*even_terminal-offset(w))*pow(3**n, -1, m)) % m


def exact_cylinders():
    residues = labels = parity_labels = 0
    for n in range(1, 14):
        q = 1 << (n+1)
        direct = defaultdict(list)
        for x in range(q):
            w, end = get_word(x, n)
            assert (1 << n)*end == 3**n*x + offset(w)
            direct[w].append(x)
        predicted = {}
        kcounts = Counter()
        parity = Counter()
        for w in words(n):
            m, r = cylinder(w)
            predicted[w] = list(range(r, q, m))
            z = tuple(d == 1 for d in w)
            kcounts[sum(z)] += 1
            parity[z] += q//m
        assert direct == predicted
        for k in range(n+1):
            e = n-k
            expected = (1 << e)*comb(k+1, e) if e <= k+1 else 0
            assert kcounts[k] == expected
        for z, mult in parity.items():
            k = sum(z)
            assert F(mult, q) == F(1, 1 << (k + (not z[-1])))
            increments = sum(2*b+a-2 for a,b in zip(z,z[1:]))
            assert 3*(3*k-2*n) == 3*increments + 2*(3*z[0]-2) + (3*z[-1]-2)
        assert sum(parity.values()) == q
        assert sum(F(mult, q)*F(sum(z)*3-2*n, 3)**2 for z,mult in parity.items()) <= 2*n
        residues += q
        labels += len(predicted)
        parity_labels += len(parity)
    signed = 0
    for x in range(-250, 251):
        for n in (1, 3, 8, 16):
            w, end = get_word(x, n)
            m,r = cylinder(w)
            assert x % m == r
            assert (1 << n)*end == 3**n*x + offset(w)
            signed += 1
    print(f"exact cylinders: {residues} dyadic residues, {labels} admissible correction words, {parity_labels} parity words, {signed} signed affine cases")


def f_rational(x):
    d = correction(x.numerator*pow(x.denominator, -1, 4) % 4)
    return (3*x+d)/2, d


def exact_periodic():
    points = 0
    for n in range(1,13):
        solutions = set()
        for w in words(n):
            if w[0] != 1 and w[-1] != 1:
                continue
            seed = F(-offset(w), 3**n-2**n)
            assert F(-8,5) <= seed <= F(-2,5)
            if w[0] == 1:
                assert F(-7,5) <= seed <= F(-3,5)
            elif w[0] == 0:
                assert F(-14,15) <= seed <= F(-2,5)
            else:
                assert F(-8,5) <= seed <= F(-16,15)
            x = seed
            for d in w:
                x, got = f_rational(x)
                assert d == got
            assert x == seed
            solutions.add(seed)
        assert len(solutions) == 2**n + (-1)**n
        points += len(solutions)
    b = F(2,3)
    A = (F(2,5), F(8,5))
    O = tuple(F(1,3) + b*x for x in A)
    E0, E2 = tuple(b*x for x in O), tuple(F(2,3) + b*x for x in O)
    assert (E0, O, E2) == ((F(2,5),F(14,15)),(F(3,5),F(7,5)),(F(16,15),F(8,5)))
    assert E0[1] >= O[0] and O[1] >= E2[0]
    assert (E2[1]-E0[0])/b == F(9,5)
    assert f_rational(F(-8,5))[0] == F(-7,5)
    assert f_rational(F(-2,5))[0] == F(-3,5)
    assert len({F(-15,19).numerator*pow(19,-1,4)%4, F(-13,19).numerator*pow(19,-1,4)%4, F(-10,19).numerator*pow(19,-1,4)%4}) == 3
    print(f"periodic trace and rational decoding: {points} periodic points counted by period, including repeated shorter cycles")


def stationary():
    total = 0
    for m in range(1, 15):
        q = 1 << m
        hist = [0]*q
        for x in range(2*q):
            hist[via_four(x) % q] += 4 if x & 1 else 2
        assert all(v == (8 if r & 1 else 4) for r,v in enumerate(hist))
        assert F(q*sum(v*v for v in hist), sum(hist)**2) == F(10,9)
        total += q
    print(f"stationary Haar-density pushforward: {total} dyadic cosets; all energies 10/9")


def orbit_diagnostic():
    k = 131072
    levels = (4, 8, 12, 16)
    hist = {m: Counter() for m in levels}
    x, y = 2,2
    odd = 0
    bits = []
    for _ in range(k+max(levels)):
        assert x == y
        bits.append(x & 1)
        if len(bits) <= k:
            odd += x & 1
            for m in levels:
                hist[m][x & ((1 << (m+1))-1)] += 1
        x = via_four(x)
        y = (3*y+correction(y)) >> 1
    print(f"seed 2 finite check: {odd}/{k} odd; independent signed-branch/affine updates agree")
    for m in levels:
        q = 1 << (m+1)
        ref = F(q*sum(v*v for v in hist[m].values()), k*k)
        p = defaultdict(int)
        for i in range(k):
            p[tuple(bits[i:i+m])] += 1
        e_l = fsum((c/k)*log((c/k)*(1 << (sum(z)+(not z[-1])))) for z,c in p.items())
        mean = F(sum(sum(z)*c for z,c in p.items()),m*k)
        assert abs(mean-F(odd,k)) <= F(m,k)
        assert e_l <= log(float(ref))+1e-12
        print(f"  L={m}: exact full-residue collision {ref}; parity KL {e_l:.8f} (diagnostic only)")


if __name__ == "__main__":
    exact_cylinders()
    exact_periodic()
    stationary()
    orbit_diagnostic()
