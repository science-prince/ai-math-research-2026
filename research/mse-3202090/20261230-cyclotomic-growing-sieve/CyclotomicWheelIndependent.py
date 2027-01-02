from hashlib import sha256
from json import dumps
from math import gcd, isqrt
import sys

def prime(n):
    return n >= 2 and all(n % d for d in range(2,isqrt(n)+1))

def prime_factors(n):
    return tuple(d for d in range(2,n+1) if n%d==0 and prime(d))

def witnesses(d, bound):
    result={}
    for l in range(d+1,bound+1,d):
        if not prime(l): continue
        pf=prime_factors(l-1)
        g=next(g for g in range(2,l) if all(pow(g,(l-1)//h,l)!=1 for h in pf))
        z=pow(g,(l-1)//d,l)
        rot=sorted(pow(z,k,l) for k in range(d) if gcd(k,d)==1)
        image={a*(a-1)*(a+1)%l for a in range(l)}
        for a in range(0,d,2):
            if a not in result:
                r=next((r for r in rot if (pow(r,a,l)-r)%l not in image),None)
                if r is not None: result[a]=(l,r)
        if len(result)==d//2: break
    assert len(result)==d//2
    return [(a,*result[a]) for a in range(0,d,2)]

def main():
    out={d:witnesses(d,300) for d in range(8,97,8)}
    encoded=dumps(out,separators=(',',':')).encode()
    he=sha256(encoded).hexdigest()
    assert he=='deadd0665309fe476804285910aa9e4556bf885f9744fd253fb55977ce6e2af6'
    assert sum(map(len,out.values()))==312
    assert max(l for rows in out.values() for _,l,_ in rows)==241
    if '--dump' in sys.argv: print(encoded.decode())
    print('verified 12 orders, 312 phases; max prime 241; SHA256', he)

if __name__=='__main__':
    main()
