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
def orbit(g,p):
    d=len(g)
    state=(1,)+(0,)*(d-1);ret=[]
    v=state
    while not ret or v!=state:
        assert len(ret)<p**d
        ret.append(v)
        v=tuple(((v[j-1] if j else 0)-v[-1]*g[j])%p for j in range(d))
    return ret

def fullpoly(bits,p):
    if p==2:
        a,b=0,1
        for bit in bits:
            if bit:a,b=a^b,b<<1
            else:a,b=a<<1,a^b
        return (a,)
    if p==3:
        a,b=(0,0),(1,0)
        def add(a,b):
            x,y=a;u,v=b
            A0=~(x|y);B0=~(u|v)
            return ((x&B0)|(A0&u)|(y&v), (y&B0)|(A0&v)|(x&u))
    else:
        d=(p-1).bit_length()
        a,b=(0,)*d,(1,)+(0,)*(d-1)
        def add(a,b):
            # Bitplanes; addition and comparison to p in all coefficient lanes.
            carry=0;full=[]
            for x,y in zip(a,b):
                z=x^y;full.append(z^carry);carry=(x&y)|(carry&z)
            full.append(carry)
            mask=(1<<max(x.bit_length() for x in full))-1
            dif=[];borrow=0
            for i,s in enumerate(full):
                t=mask if (p>>i)&1 else 0
                dif.append(s^t^borrow)
                borrow=((~s)&(t|borrow))|(t&borrow)
            return tuple((g&~borrow)|(s&borrow) for s,g in zip(full[:-1],dif[:-1]))
    for bit in bits:
        s=add(a,b)
        if bit:a,b=s,tuple(x<<1 for x in b)
        else:a,b=tuple(x<<1 for x in a),s
    return a

def remainder(F,g,p,mask_cache):
    if not g:return True
    seq=orbit(g,p);k=len(seq)
    if k not in mask_cache:
        n=max(a.bit_length() for a in F)
        c=(n+k-1)//k
        mask_cache[k]=((1<<(c*k))-1)//((1<<k)-1)
    mask=mask_cache[k]
    r=[0]*len(g)
    for j,vec in enumerate(seq):
        z=sum((F[i]&(mask<<j)).bit_count()<<i for i in range(len(F)))%p
        for i,x in enumerate(vec):r[i]+=z*x
    return not any(x%p for x in r)

ps=[2,3,5,7,11,13]
fP={(p,f):modkey(f,p) for p in ps for f,z in cand}
P=[q for q in range(5,6000) if all(q%j for j in range(2,math.isqrt(q)+1))]
N=1;tot=[0]*7;early=[];surv=[]
for n,prime in enumerate(P[:768],1):
    N*=prime
    if n<5:continue
    bits=tuple(map(int,bin(N)[2:]))
    todo=[f for f,z in cand if max(z)<=prime]
    tot[0]+=len(todo)
    for ip,p in enumerate(ps):
        if not todo:break
        full=fullpoly(bits,p);cache={}
        T={g:remainder(full,g,p,cache) for g in {fP[p,f] for f in todo}}
        todo=[f for f in todo if T[fP[p,f]]]
        tot[ip+1]+=len(todo)
        if p==11:early.extend((n,f) for f in todo)
    if todo:surv.extend((n,f) for f in todo)
assert not surv and tot==[248259,86004,10443,538,28,2,0]
print(json.dumps({"independent_stage_counts":tot,"before_p13":early,"final_survivors":surv},separators=(",",":")))
