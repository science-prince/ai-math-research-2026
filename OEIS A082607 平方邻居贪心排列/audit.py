"""Finite cross-checks for A082607: not a surjectivity test or sieve proof."""
from hashlib import sha256
from itertools import combinations
from math import gcd, isqrt, prod

def roots(v):
    return [r for r in range(v) if (r*r+1) % v == 0]

def direct(v, X):
    out = {}
    for y in range(1, X+1):
        z = v*y-1
        s = isqrt(z)
        if s*s == z:
            out[y] = s
    return out

def by_residues(v, X):
    out = {}
    top = isqrt(v*X-1)
    for r in roots(v):
        for s in range(r, top+1, v):
            y, rem = divmod(s*s+1, v)
            assert not rem and y not in out
            out[y] = s
    return out

def main():
    h = sha256()
    K, X = 96, 30000
    d = {}
    for v in range(1,K+1):
        d[v] = direct(v,X)
        assert d[v] == by_residues(v,X)
    edges = sum(map(len,d.values()))
    progression_checks = band_checks = 0
    for v in range(1,K+1):
        for r in roots(v):
            for cap in (v,v+1,4*v-1,4*v,9*v,10000,X):
                end = isqrt(cap//v)
                old = 0
                for i in range(end):
                    s = r+v*i
                    y = (s*s+1)//v
                    assert v*y == s*s+1 and old < y <= cap
                    old = y
                    progression_checks += 1
            for lo in (4*v,4*v+1,9*v-1,100,500,3000):
                if lo < 4*v or 4*lo > X:
                    continue
                C = sum(lo < y <= 4*lo and s%v == r for y,s in d[v].items())
                assert 4*C*C*v >= lo
                band_checks += 1
    center_pairs = common_total = gap_checks = 0
    for b,c in combinations(d,2):
        C = sorted(d[b].keys() & d[c].keys())
        center_pairs += 1
        common_total += len(C)
        C = [v for v in C if v >= 2]
        for y,z in combinations(C,2):
            s,t = d[b][y],d[c][y]
            u,w = d[b][z],d[c][z]
            delta = (c-b)*(z-y)
            assert delta == (u*t-s*w)*(u*t+s*w) > 0
            assert delta*delta >= b*c*y*y
            h.update(f"{b},{c},{y},{z},gap={delta}\n".encode())
            gap_checks += 1
    prime_list = (2,3,5,7,11,13,17,19,23,29,31,37,41,53,61)
    exclusion_sets = ((),(3,5,13),(2,7,17),(5,13,17),(3,7,11,19))
    local_checks = crt_checks = 0
    for v in range(1,257):
        for r0 in roots(v):
            r = r0+v if v%2 and r0%2 else r0
            c = (r*r+1)//v
            assert v*c == r*r+1 and c%2
            def F(t):
                return 4*v*t*t + 4*r*t + c
            for S in exclusion_sets:
                M = prod(p for p in S if p != 2)
                u = 0
                for p in S:
                    if p == 2:
                        continue
                    n = M//p
                    z = next(j for j in range(p) if F(j)%p)
                    u += n*pow(n,-1,p)*z
                u %= M
                assert gcd(F(u),M) == 1
                A,B,C = 4*v*M*M,4*M*(2*v*u+r),F(u)
                assert B*B-4*A*C == -16*M*M
                for j in (0,1,2,7,42,150):
                    w = A*j*j+B*j+C
                    assert w%2 and gcd(w,M)==1
                    assert v*w == (r+2*v*(u+M*j))**2+1
                    crt_checks += 1
                for p in prime_list:
                    exact = sum((A*j*j+B*j+C) % p == 0 for j in range(p))
                    expected = 0 if p == 2 or M%p == 0 else 1 if v%p == 0 else 2 if p%4 == 1 else 0
                    assert exact == expected < p
                    h.update(f"{v},{r0},{M},{u},{p},roots={exact}\n".encode())
                    local_checks += 1
    print(f"center range 1..{K}, y range 1..{X}: {K*X} direct tests, {edges} independently matched edges")
    print(f"root-progression witness/cap checks={progression_checks}; (L,4L] row bounds={band_checks}")
    print(f"center pairs={center_pairs}; common vertices with multiplicity={common_total}; determinant+gap checks={gap_checks}")
    print(f"finite affine/CRT witnesses={crt_checks}; independently expanded local-profile tests={local_checks}")
    print("exact audit trace SHA256",h.hexdigest())
    print("PASS. No actual omitted term, sieve result, or surjectivity result tested.")


def record_prefix_audit():
    def via_candidate():
        a = [1]
        while len(a) < 10:
            v = a[-1]
            for y in range(1,100):
                s = isqrt(v*y-1)
                if y not in a and s*s == v*y-1:
                    a.append(y)
                    break
            else:
                raise AssertionError("candidate cap exhausted")
        return a
    def via_square_root():
        a = [1]
        while len(a) < 10:
            v = a[-1]
            for s in range(300):
                y, rem = divmod(s*s+1,v)
                if not rem and y not in a:
                    a.append(y)
                    break
            else:
                raise AssertionError("square-root cap exhausted")
        return a
    a = via_candidate()
    assert a == via_square_root() == [1,2,5,10,17,26,37,50,65,34]
    modulus_rows = 0
    for q in range(5,257):
        for r in roots(q):
            if r != min(roots(q)):
                continue
            c = (r*r+1)//q
            assert 4*c <= q and c*q-r*r == 1
            def value(j):
                return q+2*r*j+c*j*j
            for begin in range(25):
                assert any(value(j)%5 == 0 and value(j)%25 != 0 for j in range(begin,begin+10))
                modulus_rows += 1
    print("record prefix, two independent exact greedy enumerators:",a)
    print(f"finite checks of simple-root ten-index windows={modulus_rows}")

if __name__ == "__main__":
    main()
    record_prefix_audit()
