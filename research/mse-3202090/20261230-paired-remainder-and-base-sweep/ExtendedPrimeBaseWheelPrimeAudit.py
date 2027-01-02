from hashlib import sha256
from math import isqrt
from json import loads,dumps
from time import monotonic
import numpy as np

def primes(n):
    complete=np.ones(n+1,dtype=np.bool_)
    complete[:2]=False
    for r in range(2,isqrt(n)+1):
        if complete[r]: complete[r*r::r]=False
    return [int(p) for p in np.flatnonzero(complete)]

def audit(rows,lo,hi):
    inv=[(p,pow(24,-1,p)) for p in primes(isqrt(hi-1)) if p>=5]
    bad=[p for p in primes(197) if p>=5 and 6983776800%(p-1)==0 and
         all(((r-1)*r*(r+1)-2)%p for r in range(p))]
    assert bad==[5,7,17,37,43,71,109,131,151], bad
    rebuilt=[]
    first=lo+(1-lo)%24
    assert first==rows[0][0]
    for start,n,primes_seen,after_global,unresolved in rows:
        assert start==first and 0<n<=1000000
        live=np.ones(n,dtype=np.bool_)
        for p,ip in inv:
            end=start+24*(n-1)
            if p*p>end: break
            first_q=max(p*p,start)
            cutoff=(first_q-start+23)//24
            hit=cutoff+((-start*ip-cutoff)%p)
            live[hit::p]=False
        got_p=int(live.sum())
        for p in bad:
            hit=(-(start+1)*pow(24,-1,p))%p
            live[hit::p]=False
        got_rem=int(live.sum())
        assert (got_p,got_rem)==(primes_seen,after_global),(start,got_p,got_rem)
        assert unresolved==0
        rebuilt.append([start,n,got_p,got_rem,unresolved])
        first=start+24*n
    assert hi<=first<hi+24
    he=sha256(dumps(rebuilt,separators=(',',':')).encode()).hexdigest()
    return he,tuple(sum(row[i] for row in rebuilt) for i in range(1,5))

if __name__=="__main__":
    import json,sys
    with open(sys.argv[1],encoding="utf8") as f: data=json.load(f)
    t=monotonic()
    digest, counts=audit(data['blocks'],data['lo'],data['hi'])
    assert digest==data['digest']
    assert counts==(375000000,50521668,27045174,0)
    print("all 375 blocks exact prime and prefilter census",counts,
          "SHA",digest,"seconds",monotonic()-t,flush=True)
