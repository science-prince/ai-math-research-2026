#!/usr/bin/env python3
"""Census for a fixed, explicitly given integer expression; no factor search."""
from hashlib import sha256
from math import gcd

HUGE = 50_000
DIRECT = 4_096
digest = sha256()
common_seven = 0
other_seven = 0
deep_seven = 0
for k in range(HUGE+1):
    n = 3*k+2
    b = n-1
    d = 3*k*k+3*k+1
    factor = 3*d*d
    # If X=factor*Q, the fixed modulus exactly preserves Q modulo cap.
    # No primality tests, factor searches, or inferred hidden factors.
    cap = 147*d
    x_reduced = (pow(b,n,factor*cap)+n) % (factor*cap)
    q, rem = divmod(x_reduced, factor)
    assert rem == 0
    assert q%3 == 1
    assert gcd(q,d) == (7 if k%7 == 1 else 1)
    assert (2*q + 6*k+1) % d == 0
    h = 81*k**4-108*k**3+36*k*k-9*k+3 + 3*k*(k-1)*(k-2)*b*b*(b-1)**3
    if k%7 == 1:
        assert q%49 == 7
        common_seven += 1
        if d%49 == 0:
            deep_seven += 1
    elif d%7 == 0:
        assert q%7 != 0
        other_seven += 1
    if k <= DIRECT:
        x_direct = b**n+n
        q_direct, rem_direct = divmod(x_direct, factor)
        assert rem_direct == 0 and q_direct % cap == q
        rnum = 2*q_direct + (6*k+1) - d*h
        assert rnum % (3*d*d) == 0
        assert gcd(q_direct,3*d*d) == (7 if k%7 == 1 else 1)
    digest.update(f"{k},{d},{q},{gcd(q,d)}\n".encode())
print("direct full-integer checks",DIRECT+1,"quotient-residue checks",HUGE+1)
print("k=1 (mod 7) checks",common_seven,"thereof d=0 (mod 49)",deep_seven)
print("other d=0 (mod 7) checks",other_seven)
print("quotient-residue digest",digest.hexdigest())
for k in (0,1,2,5,22):
    n=3*k+2
    d=3*k*k+3*k+1
    q=((n-1)**n+n)//(3*d*d)
    print("fixture",k,n,d,q%3,q%49,gcd(q,d))
