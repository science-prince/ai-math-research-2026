import math
def stable(a):
    a=list(a)
    while len(a)>1:
        C,L=a[0],a[-1]
        if abs(C)>=abs(L):return False
        b=list(reversed(a))
        a=[L*x-C*y for x,y in zip(a[1:],b[1:])]
        g=math.gcd(*a)
        if g>1:a=[x//g for x in a]
    return bool(a[0])
def factor_sqf(v):
    ans=[]
    for p in range(2,math.isqrt(v)+1):
        if v%p==0:
            v//=p
            if v%p==0:return []
            ans.append(p)
    if v>1:ans.append(v)
    return ans
def qroot(a,x):
    for q in range(1,a[-1]+1):
        if a[-1]%q==0:
            for e in (-1,1):
                if sum(co*e**j*q**(len(a)-1-j) for j,co in enumerate(a))==0:return True
    return False
def check(a):
    d=len(a)-1
    v=sum(x<<j for j,x in enumerate(a))
    if v<=1 or v%3==0 or sum(a)<=0 or qroot(a,a[-1]):return False
    fac=factor_sqf(v)
    if not fac:return False
    if not stable([a[d-i]*4**i for i in range(d+1)]):return False
    # Polynomial v^d F(2+1/v).
    inv2=[sum(a[j]*math.comb(j,d-i)*2**(j-d+i) for j in range(d-i,d+1)) for i in range(d+1)]
    if not stable(inv2):return False
    return tuple(fac)
out={2:[],3:[]}
for a in range(1,16):
    for b in (a,a+2):
        f=(1,b,a)
        if primes:=check(f):out[2].append((f,primes))
for a in range(1,64):
    for c in range(-11,12):
        for b in (a+c,a+c-2):
            f=(1,c,b,a)
            if primes:=check(f):out[3].append((f,primes))

import hashlib,json
from functools import lru_cache
cand=[((1,2),(5,))]+out[2]+out[3]

def modkey(f,p):
    t=[a%p for a in f]
    while t[-1]==0:t.pop()
    if len(t)==1:return ()
    r=pow(t[-1],-1,p)
    return tuple(a*r%p for a in t[:-1])

@lru_cache(None)
def proc_tab(g,p):
    d=len(g);P=p**d
    def enc(x):return sum(v*p**i for i,v in enumerate(x))
    def add(a,b):
        z=0;c=1
        for _ in range(d):
            z+=((a%p+b%p)%p)*c;a//=p;b//=p;c*=p
        return z
    def sh(a):
        end=a//(p**(d-1));a*=p
        return enc([((a//p**i)%p-end*g[i])%p for i in range(d)])
    shifts=[sh(a) for a in range(P)]
    T=[[],[]]
    for a in range(P):
        for b in range(P):
            s=add(a,b)
            T[0].append(shifts[a]*P+s)
            T[1].append(s*P+shifts[b])
    return T,P

def multiple(bits,g,p):
    if not g:return True
    d=len(g)
    if p**(2*d)<=1000:
        T,P=proc_tab(g,p)
        a=1
        for bit in bits:a=T[bit][a]
        return a//P==0
    a=(0,)*d;b=(1,)+(0,)*(d-1)
    for bit in bits:
        s=tuple((x+y)%p for x,y in zip(a,b))
        if bit:a,b=s,tuple(((b[i-1] if i else 0)-b[-1]*g[i])%p for i in range(d))
        else:a,b=tuple(((a[i-1] if i else 0)-a[-1]*g[i])%p for i in range(d)),s
    return not any(a)

def exact_remainder(n,f):
    d=len(f)-1;a=(0,)*d;b=(1,)+(0,)*(d-1)
    # Work with integral z = lc(f) * x, so z is a root of a monic polynomial.
    lead=f[-1]
    rel=tuple(f[j]*lead**(d-1-j) for j in range(d))
    def sh(v):
        return tuple((v[j-1] if j else 0)-v[-1]*rel[j] for j in range(d))
    for bit in bin(n)[2:]:
        s=tuple(lead*(x+y) for x,y in zip(a,b))
        if bit=="1":a,b=s,sh(b)
        else:a,b=sh(a),s
    return a

for n,f in [(5,(1,2)),(7,(1,1,1)),(11,(1,3,1)),(13,(1,2,2)),(15,(1,0,1)),
            (17,(1,2,1,1)),(19,(1,3,3)),(31,(1,1,1,1,1))]:
    if n not in (15,17,31):
        assert not any(exact_remainder(n,f))
        for p in (2,3,5,7,11):assert multiple([int(e) for e in bin(n)[2:]],modkey(f,p),p)
# 15 is x^3+x^2+x+1, containing x^2+1; 31 is x^4+x^3+x^2+x+1.
assert not any(exact_remainder(15,(1,0,1)))
assert not any(exact_remainder(31,(1,1,1,1,1)))

P=[q for q in range(5,6000) if all(q%j for j in range(2,math.isqrt(q)+1))]
ps=[2,3,5,7,11,13,17,19,23,31,53,101,257,1009]
fP={(p,f):modkey(f,p) for p in ps for f,z in cand}
N=1;stats=[0]*(len(ps)+1);surv=[];hits=[]
for n,pn in enumerate(P[:768],1):
    N*=pn
    if n<5:continue
    bits=tuple(map(int,bin(N)[2:]))
    a=[f for f,divs in cand if max(divs)<=pn]
    stats[0]+=len(a)
    for ip,p in enumerate(ps):
        if not a:break
        T={g:multiple(bits,g,p) for g in {fP[p,f] for f in a}}
        a=[f for f in a if T[fP[p,f]]]
        stats[ip+1]+=len(a)
    for f in a:
        surv.append([n,f])
        if not any(exact_remainder(N,f)):hits.append([n,f,str(N)])
raw=json.dumps(cand,separators=(",",":"))+"\n"
print(json.dumps({"bounds_by_degree":[1,len(out[2]),len(out[3])],"prime_moduli":ps,
    "screen_counts":stats,"survivors":surv,"factors":hits,"range":[5,768],
    "end_prime":P[767],"candidate_list_sha256":hashlib.sha256(raw.encode()).hexdigest()},separators=(",",":")))
