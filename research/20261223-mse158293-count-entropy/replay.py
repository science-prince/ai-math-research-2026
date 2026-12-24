from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb
import random

def f(x):
    q,r=divmod(x,4)
    return 6*q+(1,2,3,5)[r]

def wrd(x,n):
    for _ in range(n):
        yield x%2
        x=f(x)

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

words,types,seeds,lifts=0,0,0,0
for n in range(1,17):
    distribution=Counter(tuple(wrd(x,n)) for x in range(1<<n))
    sc,ev,od=Counter(),Counter(),Counter()
    for w,count in distribution.items():
        k=sum(w)
        assert not any(w[i]==w[i+1]==0 for i in range(n-1))
        assert count==1<<(n-k-1+w[-1])
        sc[k]+=count
        (od if w[-1] else ev)[k]+=1
        words+=1
    for k in range(n+1):
        e=n-k
        assert od[k]==C(k,e) and ev[k]+od[k]==C(k+1,e)
        assert Fraction(sc[k],1<<n)==Fraction(C(k+1,e)+C(k,e),1<<(k+1))
        if k+1>=e:
            assert 2**(k+1)*sc[k] >= (1<<n)*C(k+1,e)
            assert 2**(k+1)*sc[k] <= 2*(1<<n)*C(k+1,e)
        types+=1
    seeds+=1<<n
    if n<=12:
        branched=defaultdict(set)
        for x in range(1<<n):
            y,rs=x,[]
            for _ in range(n-1):
                rs.append(y%4)
                y=f(y)
            key=(tuple(rs),y%2)
            assert tuple(wrd(x,n)) == tuple([z%2 for z in rs]+[y%2])
            if rs:
                assert all((rs[i+1]%2)==int(rs[i]!=1) for i in range(len(rs)-1))
                assert y%2==int(rs[-1]!=1)
            branched[tuple(wrd(x,n))].add(key)
            lifts+=1
        assert sum(map(len,branched.values()))==1<<n
        assert all(len(ww)==1<<(n-sum(w)-1+w[-1]) for w,ww in branched.items())
print(f"Haar type and terminal refinement: {seeds} residues, {words} parity words, {types} type cells, {lifts} edge cylinders")

bijections=0
for m in range(1,15):
    out=set()
    for gaps in product((0,1),repeat=m):
        w=tuple(z for i,g in enumerate(gaps) for z in ((0,) if g else ()) + ((1,) if i<m-1 else ()))
        assert sum(w)==m-1 and len(w)-sum(w)==sum(gaps)
        assert not any(w[i]==w[i+1]==0 for i in range(len(w)-1))
        assert w not in out
        if w:
            assert w[-1]==1-gaps[-1]
        out.add(w)
        bijections+=1
print(f"Explicit distinct gap words and terminal flags: {bijections}")

def f2(x):
    r=x.numerator * pow(x.denominator,-1,4) %4
    return (3*x+(2,1,0,1)[r])/2

cycle=[Fraction(-28,19),Fraction(-23,19),Fraction(-25,19)]
assert [f2(x) for x in cycle]==cycle[1:]+cycle[:1]
assert [x.numerator %2 for x in cycle]==[0,1,1]
model=0
for den in range(2,65):
    for num in range(1,den):
        q=Fraction(num,den)
        m=((0,q,1-q),(1,0,0),(0,1-q,q))
        assert all(sum(row)==1 for row in m)
        assert all(sum(m[i][j] for i in range(3))==1 for j in range(3))
        model+=1
print(f"Exact rational EOO cycle and {model} doubly stochastic second-order cut tables")

rng=random.Random(158293)
tri=0
for _ in range(500):
    L,K=rng.randrange(1,30),rng.randrange(1,70)
    x=rng.randrange(100)
    r=[x]
    for j in range(L+K):
        r.append(f(r[-1]))
    s=[3*(x%2)-2 for x in r]
    odd=[x%2 for x in r]
    ts=[(1 if x%4==3 else (-1 if x%4==1 else 0)) for x in r]
    x=sum(sum(s[k:k+L])**2 for k in range(K))
    y=L*sum(z*z for z in s[:K])+2*sum((L-h)*sum(s[k]*s[k+h] for k in range(K)) for h in range(1,L))
    assert abs(x-y) <= L*(L-1)*(2*L-1)
    assert 2*abs(sum(sum(odd[k:k+L]) for k in range(K))-L*sum(odd[:K]))<=L*(L-1)
    for k in range(K):
        assert sum(s[k:k+L])+2*(odd[k+L]-odd[k])==sum(ts[k:k+L])
        tri+=1
print(f"500 independent exact triangular/window comparisons; {tri} exact residue/block identities")

mix=0
for L in (2,7,16,41,80):
    J=1600
    starts=[0]
    for j in range(1,J+1):
        starts.append(starts[-1]+3*j+2)
    # Sum the integer blocks explicitly, rather than taking any asymptotic for granted.
    w=bytearray()
    for j in range(1,J+1):
        w.extend(bytes([1])*(j+1))
        w.extend(bytes([0,1])*j)
        w.append(1)
    assert len(w)==starts[-1]
    K=len(w)-L+1
    # Exact frequency of the entire prefix.
    assert 3*sum(w)-2*len(w)==2*J
    # Mark as negligible the starts lacking a wholly internal all-odd
    # or alternating window.  Test all "good" counts, sampling all boundaries.
    good1=0
    good_alt=[0,0]
    for j in range(1,J+1):
        a=starts[j-1]
        nu=max(0,j+1-L+1)
        na=max(0,2*j-L+1)
        good1+=nu
        good_alt[0]+=(na+1)//2
        good_alt[1]+=na//2
        if nu:
            assert sum(w[a:a+L])==L
            assert sum(w[a+nu-1:a+nu-1+L])==L
        if na:
            b=a+j+1
            assert sum(w[b:b+L])==L//2
            assert sum(w[b+na-1:b+na-1+L])==(L+((na-1)%2))//2
        mix+=1
    assert K-good1-sum(good_alt)<=2*L*J
    assert abs(3*good1-K)<=4*L*J
    assert abs(good_alt[0]-good_alt[1])<=J
print(f"Growing-block example: {mix} deterministic boundary and exact type-family checks")
# Fixed-integer diagnostics, using rational count chi-squared rather than
# the proof's entropy. This is finite evidence only.
K=65536
traj=list(wrd(2,K+128))
partial=[0]
for z in traj:
    partial.append(partial[-1]+z)
print(f"Seed 2 finite odd count: {partial[K]}/{K}; fixed-depth count statistics:")
for L in (4,8,16,32,64,128):
    counts=Counter(partial[k+L]-partial[k] for k in range(K))
    law={k:Fraction(C(k+1,L-k)+C(k,L-k),1<<(k+1)) for k in range(L+1)}
    assert sum(law.values())==1 and all(law[k]>0 for k in counts)
    norm=sum(Fraction(n*n,K*K)/law[k] for k,n in counts.items())
    numer=sum(n*(3*k-2*L)**2 for k,n in counts.items())
    sq=Fraction(numer,9*L*L*K)
    # Compact deterministic digest: only integer floor of scaled rationals.
    print(f" L={L}: support={len(counts)}, centered square x10^9 floor={sq*10**9//1}, count energy x10^6 floor={norm*10**6//1}")
print("All independent checks passed.")
