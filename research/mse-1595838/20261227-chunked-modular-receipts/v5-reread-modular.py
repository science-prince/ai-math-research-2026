#!/usr/bin/env python3
"""Independently replay the exact 128-cell arithmetic of the pinned V5 leaf."""
from collections import Counter, defaultdict
import hashlib
import json
from math import gcd
from pathlib import Path
import re
import sys

raw = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest() == "c3fbe7e72560fad6df60855cfbe4be83bee149e5450343f259992efa786b9495"
s = raw.decode("utf-8")
rows = {}
for lab, n, cut, fwd, lo, hi in re.findall(r"(?m)^private def cutRow(\d+) : Row := ⟨(\d+),(\d+),(true|false),(\[[^\]]*\]),(\[[^\]]*\])⟩$", s):
    assert n == lab
    rows[int(n)] = (int(n) + (fwd == "true"), int(cut), json.loads(lo))
fibs = [0, 1]
for i in range(2, max(m for m, cut, lo in rows.values()) + 1):
    fibs.append(fibs[-1] + fibs[-2])
def known_cofactor(m, known):
    C = fibs[m]
    for p in known:
        for _ in range(64):
            if C % p: break
            C //= p
    assert fibs[m] % C == 0
    return C, fibs[m] // C

def ordered_ranks(m, C):
    ds = []
    for d in range(1,179):
        if d*d > m: break
        if m % d == 0:
            ds.append(d)
            if d*d < m: ds.append(m//d)
    ds = [d for d in ds if gcd(C, fibs[d]) != 1]
    return [r for r in ds if not any(q < r and r % q == 0 for q in ds)]

def before(a, s, x):
    return 0 if a > x else (x-a)//s + 1

def modfib(n, M):
    u, v = 0, 1 % M
    for bit in bin(n)[2:]:
        x, y = (u * (2*v-u)) % M, (u*u + v*v) % M
        u, v = (x,y) if bit == "0" else (y,(x+y) % M)
    return u

def ap_charges(g, out):
    n,a,s,k,j = g
    if k > 7:
        ap_charges((n,a,s,k-1,j), out)
        ap_charges((n,a,s,k-1,j+(1<<(k-1))), out)
    else: out[g] += 1

def unpack_tree(term, projection):
    words = re.findall(r"branch|b\d+(?:\.[12])*|\(|\)", term)
    iterator = iter(words)
    def node():
        x = next(iterator)
        if x != "(": return projection[x]
        assert next(iterator) == "branch"
        A, B = node(), node()
        assert next(iterator) == ")"
        n,a,s,k,j = A
        assert B == (n,a,s,k,j+(1<<k))
        return (n,a,s,k+1,j)
    result = node()
    assert next(iterator, None) is None
    return result

cofactors = {n: known_cofactor(m, known) for n,(m,_,known) in rows.items()}
displayed_ranks = {int(n): json.loads(L) for n,L in re.findall(r"(?m)^private theorem r(\d+) : rk cutRow\1 = (\[[^\]]*\]) :=",s)}
displayed_K = {int(n):int(k) for n,k in re.findall(r"(?m)^private abbrev k(\d+) : Nat := (\d+)$",s)}
displayed_params = {int(n):(int(m),int(cut)) for n,m,cut in re.findall(r"(?m)^private abbrev t(\d+) := Certified (\d+) k\1 (\d+)$",s)}
expected_aps = {}
expected_chunks = Counter()
for n,(m,cut,known) in rows.items():
    C,K=cofactors[n]
    assert K == displayed_K[n]
    assert displayed_params[n] == (m,cut)
    ds=ordered_ranks(m,C)
    assert ds == displayed_ranks[n]
    aps=[]
    for r in ds:
        s0=(4 if m%2 else 2 if r%2 else 1)*r
        for a in (1,2*r-1 if m%2 else s0-1):
            j=before(a,s0,1001)
            k=max(1,(before(a,s0,cut)-j).bit_length())
            one=(n,a,s0,k,j)
            aps.append(one)
            ap_charges(one,expected_chunks)
    expected_aps[n]=aps

projection={}
declared=Counter()
max_P=max_M=max_C=max_T=nt=n1=0
for b,T in re.findall(r"(?m)^private theorem (b\d+) : (t\d+ [t\d ∧]+) :=",s):
    chunks=[]
    for x in T.split(" ∧ "):
        n,a,step,k,j=map(int,x[1:].split())
        assert k<=7
        g=(n,a,step,k,j)
        declared[g]+=1
        chunks.append(g)
        m,cut,_=rows[n]
        C,K=cofactors[n]
        W=[a+d*step for d in range(j,j+(1<<k)) if 1001 < a+d*step <= cut and gcd(a+d*step,30030)==1]
        pp=1
        for w in W: pp*=w
        M=K*pp
        r=modfib(m,M)
        assert r==fibs[m]%M and r//K==C%pp and gcd(r//K,pp)==1
        max_P=max(max_P,pp.bit_length());max_M=max(max_M,M.bit_length())
        max_C=max(max_C,C.bit_length());max_T=max(max_T,len(W))
        nt+=len(W);n1+=not W
    assert 1<=len(chunks)<=4
    for i,g in enumerate(chunks):
        j=b+".2"*i+(".1" if i+1<len(chunks) else "")
        assert j not in projection
        projection[j]=g
assert expected_chunks==declared
declared_aps=defaultdict(list)
id_to_ap={}
for ident,n,a,step,term in re.findall(r"(?m)^private theorem (w\d+) : qp cutRow(\d+) (\d+) (\d+) = true := progression_yes e\2 (.+)$",s):
    n,a,step=map(int,(n,a,step))
    r=unpack_tree(term,projection)
    assert r[:3]==(n,a,step)
    id_to_ap[ident]=r
    declared_aps[n].append(r)
assert expected_aps==dict(declared_aps)
for n,P in re.findall(r"(?m)^private theorem cutGate(\d+) : wheeled cutRow\1 = true := rowOfRanks r\1 (.+)$",s):
    assert expected_aps[int(n)] == [id_to_ap[w] for w in re.findall(r"\bw\d+\b",P)]
out={"rows":len(rows),"exact_progressions":sum(map(len,declared_aps.values())),
     "exact_chunks":sum(declared.values()),"compound_declarations":len(re.findall(r"(?m)^private theorem b\d+ : t",s)),
     "candidate_factors":nt,"identity_products":n1,"max_selected_factors_per_chunk":max_T,
     "max_chunk_product_bits":max_P,"max_modulus_bits":max_M,"max_stripped_cofactor_bits":max_C,
     "all_exact_rank_orders_and_quotients":True,"all_modular_quotient_checks_and_balanced_tree_ranges":True}
assert out["rows"]==110 and out["exact_progressions"]==518 and out["exact_chunks"]==1167
print(json.dumps(out,indent=2))
