#!/usr/bin/env python3
"""Per-source exhaustive finite screen of x=y*q for odd y<=101.

The paper proves that the short congruence rows and Vieta rows cover every
odd prime q, regardless of its size. This is a Python integer replay, not Lean.
"""
import argparse
import hashlib
import math
from pathlib import Path

LIMIT = 2_000_000
EXPECTED = "f9b147cc9040fa5e1d5c6098323367bb980dbfee68986651036a1033308a1fd5"


def sieve(limit):
    flags = bytearray(b"\x01") * (limit+1)
    flags[0] = flags[1] = 0
    for p in range(2, math.isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    return flags, [p for p in range(2,limit+1) if flags[p]]


FLAGS, PRIMES = sieve(LIMIT)


def prime(n):
    if n<=LIMIT:
        return n>=2 and bool(FLAGS[n])
    assert n<(LIMIT+1)**2, ("trial primality range", n)
    return all(n%p!=0 for p in PRIMES if p*p<=n)


def factor(n):
    assert 0<n<(LIMIT+1)**2, ("trial factorization range", n)
    m=n
    out=[]
    for r in PRIMES:
        if r*r>m:
            break
        e=0
        while m%r==0:
            e+=1
            m//=r
        if e:
            out.append((r,e))
    if m>1:
        assert prime(m)
        out.append((m,1))
    assert math.prod(p**e for p,e in out)==n
    return out


def geom(q,e):
    return (q**(e+1)-1)//(q-1)


def sigma_factors(factors):
    return math.prod(geom(p,e) for p,e in factors)


def encode(factors):
    return "*".join(f"{q}^{e}" for q,e in factors)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--tsv",type=Path,help="write all candidate rows")
    args=ap.parse_args()
    table=["y\tA\tq\troute\tx\tx_factorization\tN\tN_factorization\tlhs\trhs"]
    roots=short=prime_short=discriminants=repeated=vieta=0
    max_vieta=0
    small_cases=0
    unique,unique31=set(),set()
    cofactor_false_positives=[]

    for y in range(3,102,2):
        Y=factor(y)
        A=sigma_factors((p,2*e) for p,e in Y)
        AF=factor(A)
        candidates={q:"shared-input" for q,_ in Y}
        repeated+=len(Y)
        for q,_ in factor(sigma_factors(AF)):
            if q>2:
                candidates.setdefault(q,"cofactor")

        for r,b in AF:
            assert r>=3 and r%2==1
            s,c=r**b,r**(b+1)
            residues=[z for z in range(r) if (z*z+z+1)%r==0]
            assert len(residues)<=2
            roots+=len(residues)

            for z in residues:
                for q in range(z,c+1,r):
                    if q<3 or q%2==0 or y%q==0:
                        continue
                    short+=1
                    if not prime(q):
                        continue
                    prime_short+=1
                    C=q*q+q+1
                    e,w=0,C
                    while w%r==0:
                        e+=1
                        w//=r
                    assert e>0
                    if geom(r,b+e)%q==0:
                        candidates.setdefault(q,"shared-output-short")

            for e in range(1,2*b+1):
                Q=r**e
                for k in range(1,s+1):
                    if k%r==0:
                        continue
                    discriminants+=1
                    d=2*k
                    t=d*Q-1
                    Delta=t*t+4*(c*Q-1)
                    v=math.isqrt(Delta)
                    if v*v!=Delta or v<=t or (v-t)%2:
                        continue
                    u=(v-t)//2
                    q=d*Q+u-1
                    if q<=c or d*u>=c or q%2==0 or y%q==0 or not prime(q):
                        continue
                    C=q*q+q+1
                    assert C==Q*(d*q+c) and (C//Q)%r!=0
                    assert (c-d*u)*Q==u*u-u+1 and geom(r,b+e)%q==0
                    vieta+=1
                    max_vieta=max(max_vieta,q)
                    candidates.setdefault(q,"shared-output-vieta")

        for q,route in sorted(candidates.items()):
            x=y*q
            X=factor(x)
            N=sigma_factors((p,2*e) for p,e in X)
            NF=factor(N)
            lhs,rhs=sigma_factors(NF),2*x*sigma_factors(X)
            assert all(prime(p) for p,_ in X+NF)
            if route!="shared-input" and lhs%q:
                assert route=="cofactor"
                cofactor_false_positives.append((y,q))
            assert lhs!=rhs,(y,q,lhs,rhs)
            unique.add(x)
            if y<=31:
                small_cases+=1
                unique31.add(x)
            table.append("\t".join(map(str,(y,A,q,route,x,encode(X),N,encode(NF),lhs,rhs))))

    data=("\n".join(table)+"\n").encode("ascii")
    assert (roots,short,prime_short,discriminants,repeated,vieta,max_vieta)==(
        177,41039,5774,90812,70,17,13)
    assert (len(table)-1,len(unique),max(unique),small_cases,len(unique31))==(
        176,163,181547,42,38)
    assert cofactor_false_positives==[(87,61)]
    digest=hashlib.sha256(data).hexdigest()
    assert len(data)==13444 and digest==EXPECTED
    if args.tsv:
        args.tsv.write_bytes(data)
    print(f"cofactors=50 roots={roots} short_rows={short} prime_short_rows={prime_short}")
    print(f"vieta_tests={discriminants} vieta_source_hits={vieta} max_vieta_prime={max_vieta}")
    print(f"repeated_inputs={repeated} full_evaluations={len(table)-1} distinct_x={len(unique)} solutions=0")
    print(f"table_bytes={len(data)} sha256={digest}")


if __name__=="__main__":
    main()
