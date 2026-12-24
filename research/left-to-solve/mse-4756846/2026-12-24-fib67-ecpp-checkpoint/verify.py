#!/usr/bin/env python3
"""Independent ECPP replay, using standard-library affine arithmetic only."""
from __future__ import annotations
from ast import literal_eval
from hashlib import sha256
from math import gcd
from pathlib import Path
from time import monotonic
import argparse
import json

def fib_pair(n):
    if not n:
        return 0, 1
    a, b = fib_pair(n // 2)
    c, d = a * (2 * b - a), a * a + b * b
    return (d, c + d) if n & 1 else (c, d)

def target():
    a, b = fib_pair(219)
    # Independent from the certificate generator's exact division.
    return sum((-1)**i * a**(66-i) * b**i for i in range(67))

def point_add(P, Q, a, n):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u:
        if (y + v) % n == 0:
            return None
        if y != v:
            raise ValueError("ambiguous nonvertical same-x addition")
        numer, denom = 3*x*x + a, 2*y
    else:
        numer, denom = y-v, x-u
    assert gcd(denom, n) == 1
    slope = numer * pow(denom, -1, n) % n
    X = (slope*slope - x-u) % n
    Y = (slope*(x-X)-y) % n
    return X, Y

def point_mul(k, P, a, n):
    assert k >= 0
    Q = None
    for bit in bin(k)[2:]:
        Q = point_add(Q, Q, a, n)
        if bit == "1":
            Q = point_add(Q, P, a, n)
    return Q

def make_terminal(n):
    # An untrusted hint generator; the replay below requires no SymPy.
    from sympy import factorint
    cert = {}
    def generate(p):
        if p <= 2 or str(p) in cert:
            return
        factors = {int(q): int(e) for q,e in factorint(p-1).items()}
        for q in factors:
            generate(q)
        for a in range(2, 1000):
            if pow(a,p-1,p)==1 and all(pow(a,(p-1)//q,p)!=1 for q in factors):
                cert[str(p)] = [a, factors]
                return
        raise ValueError(f"no terminal Lucas witness for {p}")
    generate(n)
    return cert

def check_terminal(n, cert):
    if n == 2:
        return
    assert n > 2
    a, raw = cert[str(n)]
    factors = {int(q):e for q,e in raw.items()}
    product = 1
    for q, e in factors.items():
        assert 2 <= q < n and e > 0
        check_terminal(q, cert)
        product *= q**e
        assert pow(a,(n-1)//q,n) != 1
    assert product == n-1 and pow(a,n-1,n) == 1

def load_rows(path):
    rows = literal_eval(path.read_text())
    assert isinstance(rows,list) and rows
    return rows

def next_prime(row):
    n,t,s,_,_ = row
    m = n + 1 - t
    assert n >= 3 and n % 2 == 1 and t*t < 4*n and m > 0
    q,r = divmod(m,s)
    assert s > 0 and r == 0 and 2 < q < n
    return q

def replay(path, n, terminal_path, generate):
    rows = load_rows(path)
    b0 = next_prime(rows[-1])
    assert b0.bit_length() <= 64, "terminal is outside this checker's registered trust contract"
    if generate:
        terminal_path.write_text(json.dumps(make_terminal(b0), sort_keys=True, indent=2) + "\n")
    terminal = json.loads(terminal_path.read_text())
    check_terminal(b0, terminal)
    assert rows[0][0] == n
    print(f"root_digits={len(str(n))} root_bits={n.bit_length()} rows={len(rows)} "
          f"terminal={b0} terminal_witnesses={len(terminal)} "
          f"certificate_sha256={sha256(path.read_bytes()).hexdigest()}", flush=True)
    st = monotonic()
    for index in range(len(rows)-1,-1,-1):
        n,t,s,a,P = rows[index]
        q = next_prime(rows[index])
        assert q == (rows[index+1][0] if index+1<len(rows) else b0)
        assert (q-1)**2 > 4*n, (index, "weak Hasse-free cutoff not met")
        a %= n
        P = tuple(v % n for v in P)
        x,y=P
        b=(y*y-x*x*x-a*x)%n
        assert gcd(2*y,n)==1 and gcd((4*a*a*a+27*b*b)*6,n)==1
        Q = point_mul(s,P,a,n)
        assert Q is not None
        assert point_mul(q,Q,a,n) is None
        print(f"row={index:03d} n_bits={n.bit_length()} q_bits={q.bit_length()} "
              f"s_bits={s.bit_length()} elapsed={monotonic()-st:.3f}s", flush=True)
    print("CERTIFICATE VERIFIED: exact Lucas base and all ECPP rows under the 2p+1 bound.")
    return len(rows)

def main():
    a = argparse.ArgumentParser()
    a.add_argument('certificate', type=Path)
    a.add_argument('terminal', type=Path)
    a.add_argument('--smoke', action='store_true')
    a.add_argument('--generate-terminal', action='store_true')
    args = a.parse_args()
    p = 10000000000000000000000013 if args.smoke else target()
    replay(args.certificate,p,args.terminal,args.generate_terminal)

if __name__ == "__main__":
    main()
