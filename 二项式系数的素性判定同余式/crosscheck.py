"""Exact arithmetic checks on a finite range, independent of Lean. No third-party dependencies."""
import math, json
from pathlib import Path

def paired(p):
    # Batch inversion of i(p-i), using only one modular inversion per block.
    mod=p**4
    S=V=0
    for start in range(1,(p+1)//2,4096):
        stop=min(start+4096,(p+1)//2)
        pref=[1]
        for i in range(start,stop):
            pref.append((pref[-1]*i*(p-i))%mod)
        inv=pow(pref.pop(),-1,mod)
        for i in range(stop-1,start-1,-1):
            w=inv*pref.pop()%mod
            S+=w
            V+=w*w
            inv=inv*i*(p-i)%mod
        assert inv==1
    S,V=2*S%mod,2*V%mod
    return S,V,(S-3*p*p*V)%mod

def prime(n):return n>=2 and all(n%i for i in range(2,math.isqrt(n)+1))

def verify():
    limit=10000
    hits=[]
    b=1
    primes=checked=0
    zeros=[]
    examples=[]
    for n in range(1,limit+1):
        b,r=divmod(b*3*(3*n-1)*(3*n-2),2*n*(2*n-1))
        assert r==0
        if b%9==3:hits.append(n)
        if n>1:assert ((b-3)%(n**3)==0)==(n%2==1 and prime(n))
        if n>=5 and prime(n):
            primes+=1
            S,V,D=paired(n)
            assert (b*b-9-54*n*n*D*(1+3*n*n*S))%n**6==0
            assert ((b-3)%n**6==0)==(D==0)
            assert D%n==0
            if D==0:zeros.append(n)
            if n in [5,7,11,13]: examples.append([n,D])
        if n%3==0:checked+=1
    assert hits==[3**k for k in range(12) if 3**k<=limit]
    large=[]
    for p in [16843,2124679]:
        assert prime(p)
        S,V,D=paired(p)
        assert D%(p*p)==0 and D%(p**3)!=0
        # Independent product modulo p^6, not using the sum formula.
        num=den=1
        for i in range(1,p):
            num=(num*(2*p+i))%(p**6)
            den=(den*i)%(p**6)
        B=(3*num*pow(den,-1,p**6))%(p**6)
        assert (B*B-9-54*p*p*D*(1+3*p*p*S))%p**6==0
        assert (B-3)%p**4==0 and (B-3)%p**5!=0
        large.append(dict(p=p,D_mod_p4=D,D_over_p2_mod_p=D//p**2%p,B_minus_3_over_p4_mod_p=(B-3)//p**4%p))
    return dict(limit=limit,positive_indices_passing_mod_9=hits,multiples_of_three_checked=checked,primes_5_to_limit=primes,vanishing_sums=zeros,examples=examples,large_primes=large)

if __name__=='__main__':
    data=verify()
    print(json.dumps(data,indent=2))
    Path('crosscheck.json').write_bytes((json.dumps(data,indent=2)+'\n').encode())
