"""Independent exact integer checks: literal binary arithmetic, carry runs, prime profiles, CRT."""
from fractions import Fraction
from hashlib import sha256
from math import prod


def primes_and_spf(N):
    spf = list(range(N+1))
    for i in range(2, int(N**.5)+1):
        if spf[i] == i:
            for j in range(i*i, N+1, i):
                if spf[j] == j:
                    spf[j] = i
    p = [0]+[i for i in range(2,N+1) if spf[i] == i]
    return p, spf

N = 240_000
p, spf = primes_and_spf(2*N)
indices = {q:j for j,q in enumerate(p) if j}
d = sha256()

def factor_ranks(n):
    l=[]
    while n>1:
        a=spf[n]
        l.append(indices[a])
        n//=a
    return l

def encode(ranks):
    return sum(1 << (j+k-1) for k,j in enumerate(ranks))

def ones_positions(x):
    while x:
        k=x&-x
        yield k.bit_length()-1
        x^=k

def decode(x):
    return prod(p[j+1-k] for k,j in enumerate(ones_positions(x)))

def arithmetic(x):
    return decode((3*x+1)//2 if x%2 else x//2)

def digit_carry(x):
    """Independent decoder/transducer, processing zero runs without bitwise multiply by 3."""
    if not x&1:
        return decode(x>>1)
    out=1
    carry=2
    k=1
    prev=-1
    for pos in ones_positions(x>>1):
        z=pos-prev-1
        if z and carry==2:
            z-=1
            k+=1
            carry=1
        if z and carry==1:
            z-=1
            out*=p[k]
            carry=0
        k+=z
        new=3+carry
        carry=new//2
        if new%2:
            out*=p[k]
        else:
            k+=1
        prev=pos
    return out*(1 if carry==0 else p[k+carry-1])

def good_ranks(r):
    return r and r[0]==1 and r[1:]==sorted(set(r[1:])) and all(j>=3 for j in r[1:])

def predicted(r):
    return 3*prod(p[j-i]**2 for i,j in enumerate(r[1:],1))

count=high=fam=0
max_outside=Fraction(0)
last_high=0
for n in range(2,N+1):
    r=factor_ranks(n)
    w=encode(r)
    a=arithmetic(w)
    assert decode(w)==n and a==digit_carry(w)
    assert 4*a<=3*n*n
    if good_ranks(r):
        fam+=1
        assert a==predicted(r)
    else:
        assert 8*a<=3*n*n
        max_outside=max(max_outside,Fraction(a,n*n))
    if 8*a>3*n*n:
        assert good_ranks(r)
        high+=1
        last_high=n
    d.update(f"{a}\n".encode())
    count+=1
print("independently factored integers:",count,"good:",fam,"above 3/8:",high,"last:",last_high)
print("literal maximum outside the rigidity family:",max_outside)

lit_fam=lit_outside=0
for w in range(1, 1<<16):
    n=decode(w)
    a=arithmetic(w)
    assert a==digit_carry(w)
    r=[j+1-k for k,j in enumerate(ones_positions(w))]
    if good_ranks(r):
        assert a==predicted(r)
        lit_fam+=1
    else:
        assert 8*a<=3*n*n
        lit_outside+=1
print("literal binary words:",lit_fam+lit_outside,"good:",lit_fam)

def check_crossings():
    count=0
    for j in (5, 20, 100, 1_000, 10_000):
        for a,b in ((0,1),(1,20),(1,4),(3,8),(1,2),(7,10),(74,100)):
            if a==0:
                continue
            n=2
            out=3
            m=0
            while out*b>a*n*n:
                n*=p[j+m]
                out*=p[j-1]**2
                m+=1
            r=[1]+list(range(j,j+m))
            assert out==arithmetic(encode(r))==digit_carry(encode(r))
            assert n==decode(encode(r))
            assert out*b<=a*n*n
            assert out*b*p[j+m-1]**2>a*n*n*p[j-1]**2
            d.update(f"{j}:{a}/{b}:{m}:{out}:{n}\n".encode())
            count+=1
        for e in (1,2,3,7):
            w=encode([1]*e+[j])
            assert arithmetic(w)==3*(2**(e-1))*p[j-1]**2
    return count

print("exact target crossings:",check_crossings(),"; sharp pure-2-power/large-prime fixtures:",20)

# Literal residue count, separately compared to the independent product denominator.
Q=p[3:6]
M=12*prod(q*q for q in Q)
bins=[0]*(2**len(Q))
for a in range(2,M,4):
    if a%3==0 or any(a%(q*q)==0 for q in Q):
        continue
    bins[sum((a%q==0)<<i for i,q in enumerate(Q))]+=1
for s,v in enumerate(bins):
    want=2*prod(q-1 if (s>>i)&1 else q*(q-1) for i,q in enumerate(Q))
    assert v==want
d.update(f"{M}:{bins}\n".encode())
print("CRT residue modulus:",M,"all bit-pattern bins:",bins)

# Exact finite product-law CDF, with a single common denominator for weights.
J=18
Q=p[3:J+1]
thresholds=(Fraction(3,8),Fraction(1,2),Fraction(5,8),Fraction(7,10),Fraction(73,100))
den=prod(q+1 for q in Q)
tot=0
above=[0]*len(thresholds)
for s in range(1<<len(Q)):
    r=[1]+[j for j in range(3,J+1) if (s>>(j-3))&1]
    mu=prod(p[j] for j in range(3,J+1) if not (s>>(j-3))&1)
    tot+=mu
    b=prod(p[j] for j in r); a=predicted(r)
    for i,t in enumerate(thresholds):
        if a*t.denominator>t.numerator*b*b:
            above[i]+=mu
assert tot==den
d.update(f"{den}:{above}\n".encode())
print("exact finite conditional law patterns:",1<<len(Q),"survival fractions for",thresholds)
print([str(Fraction(v,den)) for v in above])
print("transcript SHA256:",d.hexdigest())
print("PASS")
