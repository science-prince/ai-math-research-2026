#!/usr/bin/env python3
"""Integral independent replay: direct power divisions, not a Lean oracle."""
from hashlib import sha256
from itertools import groupby
from random import Random

POWER = (2, 3, 2, 3, 2, 2, 3, 2, 2, 3)
WINDOW = (1, 31, 10, 3, 10, 10, 3, 10, 10, 1)
UNIT = (1, 1, 3, 2, 1, 1, 1, 3, 6, 1)
UNIT_POWER = (2, 2, 2, 3, 3, 2, 2, 2, 2, 3)
STEP = (81, 9, 9, 243, 9, 9, 243, 9, 9, 729)
KNOWN = (
    2, 3, 7, 8, 22, 47, 53, 77, 92, 157, 187, 188, 192, 552, 558,
    577, 707, 772, 922, 2522, 8338, 17177, 66888, 575757, 929522, 1717177, 8888588,
)
digest = sha256()

def track(*data):
    digest.update((",".join(map(str, data)) + "\n").encode())

def bounds(d, e):
    return (-81, 81) if e == 2 else (-(9-d)**3, 729+d**3)

def falling(x, w):
    """Exactly w places, in order from units; allow block padding only."""
    for _ in range(w):
        x, dig = divmod(x, 10)
        yield dig
    assert not x

def valid(n):
    return not (set(str(n)) & (set(str(n*n)) | set(str(n*n*n))))

def inverse_from_digits(a, w):
    """Find the inverse in base 10 by one decimal division step at a time."""
    x, place = 0, 1
    for _ in range(w):
        k = next(k for k in range(10) if (a*(x+k*place)-1) % (10*place) == 0)
        x += k*place
        place *= 10
    return x

def table():
    total = 0
    rows = []
    for d, (e, w, m, u, pe) in enumerate(zip(POWER, WINDOW, STEP, UNIT, UNIT_POWER)):
        g = 9**e
        s = -((-d)**e)
        lo, hi = bounds(d, e)
        iv = inverse_from_digits(g, w)
        assert g*iv % 10**w == 1
        candidates = []
        for c in range(lo+1, hi):
            if (c-s) % m:
                continue
            block = (-c*iv) % 10**w
            ds = list(falling(block, w))
            first = ds.index(d) + 1
            assert first <= w
            candidates.append((first,c,block))
            track("carry",d,c,block,first)
        assert max(r[0] for r in candidates) == w
        first, p, witness = min(r for r in candidates if r[0] == w)
        rep = int(str(d)*u)
        actual = (rep**pe) % 10**u
        assert d in list(falling(actual, u))
        # No width less than the chosen units width forces this digit in
        # either power among occupied low places of a literal repeated block.
        for j in range(1,u):
            prior = int(str(d)*j)
            assert all(d not in list(falling((prior**q)%10**j,j)) for q in (2,3))
        print(f"d={d}: e={e}, w={w}, carries={len(candidates)}, "
              f"last-check p={p}, block={witness:0{w}d}; units e={pe}, u={u}, block={actual:0{u}d}")
        rows.append((p,witness))
        total += len(candidates)
    assert total == 235, total
    print("Signed carry classes:",total)

def run_fixtures():
    rng = Random(290790)
    nchecks = 0
    for d, (e,w,m) in enumerate(zip(POWER,WINDOW,STEP)):
        g = 9**e
        s = -((-d)**e)
        for j in range(61):
            T = 10**j
            M = T**e
            L = e*j+w
            same = d*((10**(L-j)-1)//9)
            for r in sorted({0,min(1,T-1),T-1,*[rng.randrange(T) for _ in range(14)]}):
                for leading in (1,9,15):
                    n = leading*10**L + same*T+r
                    power = n**e
                    H,Q = power%M,power//M
                    x = 9*r-d*T
                    p,remainder = divmod(g*H-x**e,M)
                    assert remainder == 0 and (p-s)%m == 0
                    lo,hi = bounds(d,e)
                    assert lo < p < hi
                    block = Q % 10**w
                    assert d in list(falling(block,w))
                    i = list(falling(block,w)).index(d)
                    assert 10**(e*j+i) <= power and str(power)[-(e*j+i+1)] == str(d)
                    track("fixture",d,j,r,leading,p,block,i)
                    nchecks += 1
    print("Power fixtures (direct exact division, with occupied zero cases):",nchecks)

def prefix_sanity():
    literal = [n for n in range(1,10001) if valid(n)]
    assert literal == [n for n in KNOWN if n <= 10000]
    count = 0
    for n in KNOWN:
        assert valid(n)
        a = str(n)[::-1]
        for L in range(1,len(a)+1):
            word = a[:L]
            j = 0
            for char, rg in groupby(word):
                r = len(list(rg))
                d = int(char)
                assert j+r < (UNIT[d] if j == 0 else POWER[d]*j+WINDOW[d])
                j += r
            for d,(e,w,u) in enumerate(zip(POWER,WINDOW,UNIT)):
                m = L - word.count(str(d))
                assert (e-1)*(L+1)+w <= ((e-1)*u+w)*e**m
                track("prefix",n,L,d,m)
                count += 1
    print("Literal 1..10,000 sanity; known terms and occupied-prefix/target checks:",len(KNOWN),count)

if __name__ == "__main__":
    table()
    run_fixtures()
    prefix_sanity()
    print("Deterministic replay SHA-256:",digest.hexdigest())
